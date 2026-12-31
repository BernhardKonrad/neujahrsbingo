#!/usr/bin/env python3
"""
7x7 Neujahrsbingo generator.

Features:
- Separated data files: config.json + real_quotes.json + decoy_quotes.json
- 7x7 board (49 cells, 16 lines: 7 rows, 7 columns, 2 diagonals, true center cell)
- Fast constraint-based topology solver:
    * 2 winning lines per card (primary + backup, sharing <= 1 cell)
    * Primary winning lines spread across rows, columns, and both diagonals
    * Every remaining line blocked by >= 1 decoy (zero unintended wins)
    * Anti-clumping cap + maximized near-miss lines (6/7 and 5/7 real)
- Timeline-aware fairness:
    * Supports exact video timestamps ('time': 'MM:SS'), normalized speech text
      positions ('pos': 0.0..1.0), or chronological index order
    * Guarantees every player's fastest winning line completes inside the tight
      late win window, with distinct win triggers when available
    * Joint multi-card optimization for low pairwise overlap, balanced pacing
      at 25%/50%/75% of the speech, and balanced decoy sources
- Independent speech-playback verification simulator & host_guide.txt report
- Print-ready A4 LaTeX PDF output via pdflatex
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import random
import re
import subprocess
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Any

# ---------------------------------------------------------------------------
# 7x7 Bingo Geometry (49 cells, 16 lines)
# ---------------------------------------------------------------------------

GRID_SIZE = 7
NUM_CELLS = GRID_SIZE * GRID_SIZE  # 49
CENTER_CELL = (GRID_SIZE // 2) * GRID_SIZE + (GRID_SIZE // 2)  # 24

LINES: list[tuple[str, str, tuple[int, ...]]] = (
    [
        (f"Zeile {r + 1}", "row", tuple(r * GRID_SIZE + c for c in range(GRID_SIZE)))
        for r in range(GRID_SIZE)
    ]
    + [
        (f"Spalte {c + 1}", "col", tuple(r * GRID_SIZE + c for r in range(GRID_SIZE)))
        for c in range(GRID_SIZE)
    ]
    + [
        ("Diagonale \\", "diag", tuple(i * GRID_SIZE + i for i in range(GRID_SIZE))),
        (
            "Diagonale /",
            "diag",
            tuple(i * GRID_SIZE + (GRID_SIZE - 1 - i) for i in range(GRID_SIZE)),
        ),
    ]
)

LINE_MASKS: list[int] = [sum(1 << c for c in cells) for _, _, cells in LINES]

# Orthogonal neighbor pairs for visual scatter scoring of decoys
NEIGHBOR_PAIRS: list[tuple[int, int]] = []
for _r in range(GRID_SIZE):
    for _c in range(GRID_SIZE):
        _i = _r * GRID_SIZE + _c
        if _c + 1 < GRID_SIZE:
            NEIGHBOR_PAIRS.append((_i, _i + 1))
        if _r + 1 < GRID_SIZE:
            NEIGHBOR_PAIRS.append((_i, _i + GRID_SIZE))


# ---------------------------------------------------------------------------
# Data Models
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RealQuote:
    idx: int
    text: str
    timeline: float          # unified numeric position (seconds, 0..1 pos, or idx)
    time_sec: int | None
    pos: float | None
    role: str | None


@dataclass(frozen=True)
class DecoyQuote:
    idx: int
    text: str
    source: str


@dataclass(frozen=True)
class BoardTopology:
    primary_line_idx: int
    backup_line_idx: int
    decoy_cells: tuple[int, ...]
    primary_trigger_cell: int
    backup_trigger_cell: int
    primary_support_cells: tuple[int, ...]  # 6 cells (may include intersection)
    backup_support_cells: tuple[int, ...]   # 5 or 6 cells (excluding intersection & trigger)
    filler_cells: tuple[int, ...]
    expected_near_misses_6: int
    expected_near_misses_5: int


@dataclass
class GeneratedCard:
    card_id: int
    topology: BoardTopology
    primary_trigger_q: int
    backup_trigger_q: int
    cell_real: dict[int, int]   # cell -> real_quote.idx
    cell_decoy: dict[int, int]  # cell -> decoy_quote.idx

    def grid_texts(
        self, real_quotes: list[RealQuote], decoy_quotes: list[DecoyQuote]
    ) -> list[list[str]]:
        grid: list[list[str]] = []
        for r in range(GRID_SIZE):
            row: list[str] = []
            for c in range(GRID_SIZE):
                cell = r * GRID_SIZE + c
                if cell in self.cell_real:
                    row.append(real_quotes[self.cell_real[cell]].text)
                else:
                    row.append(decoy_quotes[self.cell_decoy[cell]].text)
            grid.append(row)
        return grid

    @property
    def real_set(self) -> set[int]:
        return set(self.cell_real.values())

    @property
    def decoy_set(self) -> set[int]:
        return set(self.cell_decoy.values())


# ---------------------------------------------------------------------------
# Time & Position Parsing / Formatting
# ---------------------------------------------------------------------------


def parse_time_sec(value: Any) -> int | None:
    if value is None:
        return None
    if isinstance(value, (int, float)):
        return int(value)
    if isinstance(value, str):
        parts = value.strip().split(":")
        if len(parts) == 2:
            return int(parts[0]) * 60 + int(parts[1])
        if len(parts) == 3:
            return int(parts[0]) * 3600 + int(parts[1]) * 60 + int(parts[2])
    raise ValueError(f"Unsupported timestamp format: {value!r} (expected 'MM:SS' or seconds)")


def format_position(q: RealQuote, timeline_mode: str) -> str:
    if timeline_mode == "time" and q.time_sec is not None:
        mins, secs = divmod(q.time_sec, 60)
        return f"{mins:02d}:{secs:02d} (#{q.idx + 1:02d})"
    if timeline_mode == "pos" and q.pos is not None:
        return f"{q.pos * 100:5.1f}% (#{q.idx + 1:02d})"
    return f"#{q.idx + 1:02d}"


# ---------------------------------------------------------------------------
# Data Loading & Optional Speech-Text Verification
# ---------------------------------------------------------------------------


def load_inputs(
    config_path: Path,
    real_path_override: Path | None = None,
    decoy_path_override: Path | None = None,
    speech_text_path: Path | None = None,
) -> tuple[dict[str, Any], dict[str, Any], list[RealQuote], list[DecoyQuote], str]:
    cfg = json.loads(config_path.read_text(encoding="utf-8"))
    meta = dict(cfg["meta"])
    settings = dict(cfg.get("settings", {}))
    files = cfg.get("files", {})

    base_dir = config_path.resolve().parent
    real_path = real_path_override or (base_dir / files.get("real_quotes", "real_quotes.json"))
    decoy_path = decoy_path_override or (base_dir / files.get("decoy_quotes", "decoy_quotes.json"))

    real_raw_doc = json.loads(real_path.read_text(encoding="utf-8"))
    decoy_raw_doc = json.loads(decoy_path.read_text(encoding="utf-8"))

    # Allow real_quotes.json to supply a video_url if present
    if real_raw_doc.get("video_url"):
        meta["video_url"] = real_raw_doc["video_url"]

    raw_real: list[dict[str, Any]] = real_raw_doc["real_quotes"]
    raw_decoy: list[dict[str, Any]] = decoy_raw_doc["decoy_quotes"]

    # Optional: load speech full text to verify first occurrences and decoy absence
    speech_lower: str | None = None
    if speech_text_path is not None:
        speech_text = speech_text_path.read_text(encoding="utf-8")
        speech_lower = speech_text.casefold()

    # Determine timeline mode: 'time' > 'pos' > 'index'
    all_have_time = all(item.get("time") is not None for item in raw_real)
    all_have_pos = all(item.get("pos") is not None for item in raw_real)
    if all_have_time:
        timeline_mode = "time"
    elif all_have_pos:
        timeline_mode = "pos"
    elif speech_lower is not None:
        # Auto-compute normalized first-occurrence pos from speech text (using optional 'match' substring)
        timeline_mode = "pos"
        for item in raw_real:
            needle = (item.get("match") or item["text"]).strip().casefold()
            idx_in_text = speech_lower.find(needle)
            if idx_in_text < 0:
                raise ValueError(
                    f"Real quote not found verbatim in {speech_text_path.name}: {needle!r}"
                )
            item["pos"] = round(idx_in_text / max(1, len(speech_lower)), 4)
    else:
        timeline_mode = "index"

    # Sort chronologically if explicit time or pos is present
    indexed_real = list(enumerate(raw_real))
    if timeline_mode == "time":
        indexed_real.sort(key=lambda pair: (parse_time_sec(pair[1]["time"]), pair[0]))
    elif timeline_mode == "pos":
        indexed_real.sort(key=lambda pair: (float(pair[1]["pos"]), pair[0]))

    real_quotes: list[RealQuote] = []
    seen_texts: set[str] = set()
    for new_idx, (_, item) in enumerate(indexed_real):
        text = item["text"].strip()
        if not text:
            raise ValueError(f"Empty real quote at index {new_idx}")
        norm = text.casefold()
        if norm in seen_texts:
            raise ValueError(f"Duplicate real quote: {text!r}")
        seen_texts.add(norm)

        t_sec = parse_time_sec(item.get("time"))
        pos_val = float(item["pos"]) if item.get("pos") is not None else None
        if speech_lower is not None:
            needle = (item.get("match") or text).strip().casefold()
            found_at = speech_lower.find(needle)
            if found_at < 0:
                raise ValueError(
                    f"Real quote not found verbatim in {speech_text_path.name}: {needle!r}"
                )

        if timeline_mode == "time":
            tl = float(t_sec)
        elif timeline_mode == "pos":
            tl = float(pos_val)
        else:
            tl = float(new_idx)

        role = item.get("role")
        if role == "last":
            role = "backup"
        real_quotes.append(
            RealQuote(
                idx=new_idx,
                text=text,
                timeline=tl,
                time_sec=t_sec,
                pos=pos_val,
                role=role,
            )
        )

    decoy_quotes: list[DecoyQuote] = []
    for idx, item in enumerate(raw_decoy):
        text = item["text"].strip()
        if not text:
            raise ValueError(f"Empty decoy quote at index {idx}")
        norm = text.casefold()
        if norm in seen_texts:
            raise ValueError(f"Duplicate quote (or collision with real_quotes): {text!r}")
        if speech_lower is not None and norm in speech_lower:
            raise ValueError(
                f"Decoy quote actually appears in {speech_text_path.name}: {text!r}"
            )
        seen_texts.add(norm)
        decoy_quotes.append(
            DecoyQuote(
                idx=idx,
                text=text,
                source=item.get("source", "Unbekannt").strip(),
            )
        )

    return meta, settings, real_quotes, decoy_quotes, timeline_mode


def partition_timeline(
    real_quotes: list[RealQuote],
    timeline_mode: str,
    num_cards: int,
    backup_quotes_count: int,
    max_win_spread_pos: float,
    max_win_spread_seconds: int,
) -> tuple[list[int], list[int]]:
    """
    Determine (primary_winner_indices, backup_winner_indices) in chronological order.
    Guarantees every backup trigger occurs strictly after every primary trigger,
    and enough earlier quotes exist for 7-cell lines.
    """
    n = len(real_quotes)

    # 1. Backup pool (closing quotes at the very end of the speech)
    explicit_backups = [q.idx for q in real_quotes if q.role == "backup"]
    if explicit_backups:
        backup_indices = explicit_backups
    else:
        count = max(1, min(backup_quotes_count, max(1, n - 24)))
        backup_indices = list(range(n - count, n))

    min_backup_idx = min(backup_indices)
    min_backup_tl = real_quotes[min_backup_idx].timeline

    # 2. Primary winner pool (strictly earlier than earliest backup quote)
    explicit_winners = [q.idx for q in real_quotes if q.role == "winner"]
    if explicit_winners:
        winner_indices = [
            idx
            for idx in explicit_winners
            if idx < min_backup_idx and real_quotes[idx].timeline < min_backup_tl
        ]
        if not winner_indices:
            raise ValueError("Explicit 'winner' quotes must occur strictly before 'backup' quotes.")
        return winner_indices, backup_indices

    # Need at least 12 earlier quotes so L1 (6) + L2 (5-6) have plenty of choices
    earliest_allowed = max(12, min(18, min_backup_idx - 1))
    eligible = [
        q.idx
        for q in real_quotes[:min_backup_idx]
        if q.idx >= earliest_allowed and q.timeline < min_backup_tl
    ]
    if not eligible:
        raise ValueError(
            f"Not enough real quotes ({n}) to form a late win window on a 7x7 board."
        )

    if timeline_mode in ("time", "pos"):
        max_spread = float(max_win_spread_seconds) if timeline_mode == "time" else float(max_win_spread_pos)
        latest_tl = real_quotes[eligible[-1]].timeline
        in_spread = [
            idx for idx in eligible if latest_tl - real_quotes[idx].timeline <= max_spread
        ]
        if len(in_spread) >= num_cards:
            # Pick the tightest contiguous sub-window of size `num_cards` inside the late window
            best_slice = in_spread[-num_cards:]
            best_span = (
                real_quotes[best_slice[-1]].timeline - real_quotes[best_slice[0]].timeline
            )
            for start in range(len(in_spread) - num_cards + 1):
                cand = in_spread[start : start + num_cards]
                span = real_quotes[cand[-1]].timeline - real_quotes[cand[0]].timeline
                if span <= best_span:
                    best_span = span
                    best_slice = cand
            winner_indices = best_slice
        elif len(in_spread) >= min(4, num_cards):
            winner_indices = in_spread
        else:
            winner_indices = eligible[-min(num_cards, len(eligible)) :]
    else:
        winner_indices = eligible[-min(num_cards, len(eligible)) :]

    return winner_indices, backup_indices


# ---------------------------------------------------------------------------
# Stage 1: Fast 7x7 Topology Constraint Solver
# ---------------------------------------------------------------------------


def _score_decoy_mask(
    mask: int,
    other_masks: list[int],
    max_cap: int,
) -> tuple[int, int, int, int, int]:
    """
    Score a decoy bitmask on 7x7 (higher is better):
      1. unblocked_neg: 0 if all 14 remaining lines have >=1 decoy (hard requirement)
      2. within_cap:    1 if no remaining line exceeds max_cap decoys (anti-clumping)
      3. near_miss_6:   number of lines with exactly 1 decoy (6/7 real - max suspense!)
      4. near_miss_5:   number of lines with exactly 2 decoys (5/7 real)
      5. neg_adj_pairs: fewer orthogonally adjacent decoy pairs (evenly scattered)
    """
    unblocked = 0
    near6 = 0
    near5 = 0
    max_on_line = 0
    for lm in other_masks:
        hits = (mask & lm).bit_count()
        if hits == 0:
            unblocked += 1
        elif hits == 1:
            near6 += 1
        elif hits == 2:
            near5 += 1
        if hits > max_on_line:
            max_on_line = hits

    within_cap = 1 if max_on_line <= max_cap else 0
    adj_pairs = sum(1 for a, b in NEIGHBOR_PAIRS if (mask & (1 << a)) and (mask & (1 << b)))
    return (-unblocked, within_cap, near6 * 3 + near5, -max_on_line, -adj_pairs)


def solve_decoy_mask_7x7(
    primary_line_idx: int,
    backup_line_idx: int,
    nulls_per_card: int,
    rng: random.Random,
    restarts: int = 8,
    steps_per_restart: int = 450,
) -> tuple[tuple[int, int, int, int, int], int, int, int] | None:
    """
    Find a valid, well-scattered 7x7 decoy bitmask of size `nulls_per_card`
    disjoint from primary_line and backup_line that blocks all 14 other lines.
    Returns (score, mask, near6, near5) or None if infeasible.
    """
    forbidden = LINE_MASKS[primary_line_idx] | LINE_MASKS[backup_line_idx]
    available = [c for c in range(NUM_CELLS) if not (forbidden & (1 << c))]
    if nulls_per_card > len(available):
        return None

    other_masks = [
        LINE_MASKS[i]
        for i in range(len(LINES))
        if i != primary_line_idx and i != backup_line_idx
    ]

    # Minimum possible max-per-line across the tighter axis (rows or cols)
    blocked_rows = sum(
        1 for i, (_, cat, _) in enumerate(LINES)
        if cat == "row" and i != primary_line_idx and i != backup_line_idx
    )
    blocked_cols = sum(
        1 for i, (_, cat, _) in enumerate(LINES)
        if cat == "col" and i != primary_line_idx and i != backup_line_idx
    )
    tight_axis = min(blocked_rows, blocked_cols)
    # Allow at most ceil(k / tight_axis) + 1 (or 4 when k <= 20) to balance anti-clumping & near-misses
    min_possible_max = math.ceil(nulls_per_card / tight_axis)
    max_cap = min(GRID_SIZE - 2, max(min_possible_max, 4 if nulls_per_card <= 22 else min_possible_max + 1))

    best_overall_score: tuple[int, int, int, int, int] | None = None
    best_overall_mask = 0

    avail_set = set(available)

    for _ in range(restarts):
        # Greedy construction: cover unblocked lines first
        chosen: set[int] = set()
        mask = 0
        rem = list(available)
        rng.shuffle(rem)

        while len(chosen) < nulls_per_card:
            unblocked_lines = [lm for lm in other_masks if (mask & lm) == 0]
            if unblocked_lines:
                # Pick a cell that covers the most currently unblocked lines
                best_hits = -1
                best_cands: list[int] = []
                for c in rem:
                    if c in chosen:
                        continue
                    bit = 1 << c
                    h = sum(1 for lm in unblocked_lines if lm & bit)
                    if h > best_hits:
                        best_hits = h
                        best_cands = [c]
                    elif h == best_hits:
                        best_cands.append(c)
                pick = rng.choice(best_cands)
            else:
                # Fill remaining slots randomly
                pool = [c for c in rem if c not in chosen]
                pick = rng.choice(pool)
            chosen.add(pick)
            mask |= 1 << pick

        cur_score = _score_decoy_mask(mask, other_masks, max_cap)
        chosen_list = list(chosen)
        free_list = list(avail_set - chosen)

        # Local swap search
        if free_list:
            for _ in range(steps_per_restart):
                i_out = rng.randrange(len(chosen_list))
                i_in = rng.randrange(len(free_list))
                c_out = chosen_list[i_out]
                c_in = free_list[i_in]
                cand_mask = (mask ^ (1 << c_out)) | (1 << c_in)
                cand_score = _score_decoy_mask(cand_mask, other_masks, max_cap)
                if cand_score >= cur_score:
                    mask = cand_mask
                    cur_score = cand_score
                    chosen_list[i_out] = c_in
                    free_list[i_in] = c_out

        if cur_score[0] == 0:  # valid (0 unblocked lines)
            if best_overall_score is None or cur_score > best_overall_score:
                best_overall_score = cur_score
                best_overall_mask = mask

    if best_overall_score is None:
        return None

    near6 = sum(1 for lm in other_masks if (best_overall_mask & lm).bit_count() == 1)
    near5 = sum(1 for lm in other_masks if (best_overall_mask & lm).bit_count() == 2)
    return best_overall_score, best_overall_mask, near6, near5


def build_card_topologies(
    num_cards: int,
    nulls_per_card: int,
    rng: random.Random,
) -> list[BoardTopology]:
    """
    Assign each card a distinct primary winning line (spread across rows,
    columns, and both diagonals) and a diverse backup line, paired with a
    valid, well-scattered 7x7 decoy mask.
    """
    rows = [i for i, (_, cat, _) in enumerate(LINES) if cat == "row"]
    cols = [i for i, (_, cat, _) in enumerate(LINES) if cat == "col"]
    diags = [i for i, (_, cat, _) in enumerate(LINES) if cat == "diag"]
    rng.shuffle(rows)
    rng.shuffle(cols)
    rng.shuffle(diags)

    # Ensure both diagonals + balanced rows and columns appear among primary lines
    primary_order: list[int] = []
    buckets = [rows, cols, diags]
    while len(primary_order) < num_cards:
        added_any = False
        for b in buckets:
            if b and len(primary_order) < num_cards:
                primary_order.append(b.pop(0))
                added_any = True
        if not added_any:
            all_lines = list(range(len(LINES)))
            rng.shuffle(all_lines)
            primary_order.extend(all_lines[: num_cards - len(primary_order)])

    rng.shuffle(primary_order)

    used_pairs: set[frozenset[int]] = set()
    used_backups: Counter[int] = Counter()
    topologies: list[BoardTopology] = []

    for p_idx in primary_order:
        p_cat = LINES[p_idx][1]
        # Prefer backup lines of a different category (gives natural intersection & spread)
        cand_backups = [i for i in range(len(LINES)) if i != p_idx]
        rng.shuffle(cand_backups)
        # Prioritize fresh pairs and different category, test up to 6 diverse backups
        cand_backups.sort(
            key=lambda b: (
                0 if frozenset((p_idx, b)) not in used_pairs else 1,
                0 if LINES[b][1] != p_cat else 1,
                used_backups[b],
            )
        )

        best_choice = None
        for b_idx in cand_backups[:6]:
            solved = solve_decoy_mask_7x7(p_idx, b_idx, nulls_per_card, rng)
            if solved is None:
                continue
            score, mask, near6, near5 = solved
            pair_fresh = 1 if frozenset((p_idx, b_idx)) not in used_pairs else 0
            diff_cat = 1 if LINES[b_idx][1] != p_cat else 0
            rank = (score[1], pair_fresh, score[2], diff_cat, score[3], score[4])
            if best_choice is None or rank > best_choice[0]:
                best_choice = (rank, b_idx, mask, near6, near5)

        if best_choice is None:
            raise ValueError(
                f"Could not find a valid 7x7 decoy layout for nulls_per_card={nulls_per_card}."
            )

        _, b_idx, chosen_mask, near6, near5 = best_choice
        used_pairs.add(frozenset((p_idx, b_idx)))
        used_backups[b_idx] += 1

        decoy_cells = tuple(c for c in range(NUM_CELLS) if chosen_mask & (1 << c))
        decoy_set = set(decoy_cells)

        p_cells = set(LINES[p_idx][2])
        b_cells = set(LINES[b_idx][2])
        inter = p_cells & b_cells

        p_only = sorted(p_cells - inter)
        b_only = sorted(b_cells - inter)
        p_trigger_cell = rng.choice(p_only)
        b_trigger_cell = rng.choice(b_only)

        p_support = tuple(sorted(p_cells - {p_trigger_cell}))
        b_support = tuple(sorted(b_cells - {b_trigger_cell} - inter))
        filler = tuple(sorted(set(range(NUM_CELLS)) - decoy_set - p_cells - b_cells))

        topologies.append(
            BoardTopology(
                primary_line_idx=p_idx,
                backup_line_idx=b_idx,
                decoy_cells=decoy_cells,
                primary_trigger_cell=p_trigger_cell,
                backup_trigger_cell=b_trigger_cell,
                primary_support_cells=p_support,
                backup_support_cells=b_support,
                filler_cells=filler,
                expected_near_misses_6=near6,
                expected_near_misses_5=near5,
            )
        )

    return topologies


# ---------------------------------------------------------------------------
# Stage 2 & 3: Joint Multi-Card Optimizer (Fairness + Low Overlap + Pacing)
# ---------------------------------------------------------------------------


def assign_triggers(
    num_cards: int,
    winner_indices: list[int],
    backup_indices: list[int],
    rng: random.Random,
) -> tuple[list[int], list[int]]:
    if len(winner_indices) >= num_cards:
        primary_pool = list(winner_indices[-num_cards:])
    else:
        primary_pool = [winner_indices[i % len(winner_indices)] for i in range(num_cards)]
    rng.shuffle(primary_pool)

    backup_pool = [backup_indices[i % len(backup_indices)] for i in range(num_cards)]
    rng.shuffle(backup_pool)

    return primary_pool, backup_pool


def build_and_optimize_cards(
    topologies: list[BoardTopology],
    real_quotes: list[RealQuote],
    decoy_quotes: list[DecoyQuote],
    winner_indices: list[int],
    backup_indices: list[int],
    rng: random.Random,
) -> list[GeneratedCard]:
    num_cards = len(topologies)
    num_real = len(real_quotes)
    num_decoy = len(decoy_quotes)
    decoy_per_card = len(topologies[0].decoy_cells)
    real_per_card = NUM_CELLS - decoy_per_card

    if num_real < real_per_card:
        raise ValueError(
            f"Need at least {real_per_card} real_quotes for 7x7 with nulls_per_card={decoy_per_card}, "
            f"got {num_real}."
        )
    if num_decoy < decoy_per_card:
        raise ValueError(
            f"Need at least {decoy_per_card} decoy_quotes for 7x7 with nulls_per_card={decoy_per_card}, "
            f"got {num_decoy}."
        )

    primary_triggers, backup_triggers = assign_triggers(
        num_cards, winner_indices, backup_indices, rng
    )

    t0 = real_quotes[0].timeline
    t1 = real_quotes[-1].timeline
    checkpoints = [t0 + frac * (t1 - t0) for frac in (0.25, 0.50, 0.75)]
    quote_pos = [q.timeline for q in real_quotes]

    def allowed_before(trigger_q: int) -> list[int]:
        t_lim = real_quotes[trigger_q].timeline
        return [q.idx for q in real_quotes if q.idx < trigger_q and q.timeline < t_lim]

    # --- Initial greedy feasible assignment ---
    cards: list[GeneratedCard] = []
    real_usage: Counter[int] = Counter()
    decoy_usage: Counter[int] = Counter()

    all_real_indices = list(range(num_real))
    all_decoy_indices = list(range(num_decoy))

    def pick_least_used(pool: list[int], k: int, forbidden: set[int], usage: Counter[int]) -> list[int]:
        cands = [x for x in pool if x not in forbidden]
        if len(cands) < k:
            raise ValueError(f"Not enough eligible quotes ({len(cands)}) to fill {k} slots.")
        rng.shuffle(cands)
        cands.sort(key=lambda x: usage[x])
        chosen = cands[:k]
        for x in chosen:
            usage[x] += 1
        return chosen

    for i, topo in enumerate(topologies):
        w1 = primary_triggers[i]
        w2 = backup_triggers[i]
        used_r: set[int] = {w1, w2}
        real_usage[w1] += 1
        real_usage[w2] += 1

        cell_real: dict[int, int] = {
            topo.primary_trigger_cell: w1,
            topo.backup_trigger_cell: w2,
        }

        p_sup_quotes = pick_least_used(
            allowed_before(w1), len(topo.primary_support_cells), used_r, real_usage
        )
        used_r.update(p_sup_quotes)
        for cell, q_idx in zip(topo.primary_support_cells, p_sup_quotes):
            cell_real[cell] = q_idx

        b_sup_quotes = pick_least_used(
            allowed_before(w2), len(topo.backup_support_cells), used_r, real_usage
        )
        used_r.update(b_sup_quotes)
        for cell, q_idx in zip(topo.backup_support_cells, b_sup_quotes):
            cell_real[cell] = q_idx

        filler_quotes = pick_least_used(
            all_real_indices, len(topo.filler_cells), used_r, real_usage
        )
        used_r.update(filler_quotes)
        for cell, q_idx in zip(topo.filler_cells, filler_quotes):
            cell_real[cell] = q_idx

        chosen_decoys = pick_least_used(all_decoy_indices, decoy_per_card, set(), decoy_usage)
        cell_decoy = dict(zip(topo.decoy_cells, chosen_decoys))

        cards.append(
            GeneratedCard(
                card_id=i + 1,
                topology=topo,
                primary_trigger_q=w1,
                backup_trigger_q=w2,
                cell_real=cell_real,
                cell_decoy=cell_decoy,
            )
        )

    # --- Local search optimization for REAL quotes ---
    if num_cards > 1 and num_real > real_per_card:
        real_sets = [set(c.cell_real.values()) for c in cards]
        l1_sets = [
            {c.cell_real[cell] for cell in LINES[c.topology.primary_line_idx][2]}
            for c in cards
        ]
        card_slots: list[list[tuple[int, list[int], bool]]] = []
        for c in cards:
            topo = c.topology
            slots: list[tuple[int, list[int], bool]] = []
            pool_p = allowed_before(c.primary_trigger_q)
            pool_b = allowed_before(c.backup_trigger_q)
            for cell in topo.primary_support_cells:
                slots.append((cell, pool_p, True))
            for cell in topo.backup_support_cells:
                slots.append((cell, pool_b, False))
            for cell in topo.filler_cells:
                slots.append((cell, all_real_indices, False))
            card_slots.append(slots)

        def real_energy() -> float:
            max_ov = 0
            sum_ov_sq = 0
            sum_l1_ov_sq = 0
            for a in range(num_cards):
                sa = real_sets[a]
                la = l1_sets[a]
                for b in range(a + 1, num_cards):
                    ov = len(sa & real_sets[b])
                    if ov > max_ov:
                        max_ov = ov
                    sum_ov_sq += ov * ov
                    l1_ov = len(la & l1_sets[b])
                    sum_l1_ov_sq += l1_ov * l1_ov

            counts = Counter()
            for s in real_sets:
                counts.update(s)
            mean_u = (num_cards * real_per_card) / num_real
            usage_var = sum((counts[q] - mean_u) ** 2 for q in range(num_real))

            pacing_pen = 0.0
            for cp in checkpoints:
                marks = [sum(1 for q in s if quote_pos[q] <= cp) for s in real_sets]
                mean_m = sum(marks) / num_cards
                pacing_pen += sum((m - mean_m) ** 2 for m in marks)

            return (
                4.0 * (max_ov ** 2)
                + 1.0 * sum_ov_sq
                + 1.5 * sum_l1_ov_sq
                + 2.5 * usage_var
                + 1.2 * pacing_pen
            )

        cur_e = real_energy()
        iterations = 8000
        for step in range(iterations):
            ci = rng.randrange(num_cards)
            cell, pool, is_l1 = rng.choice(card_slots[ci])
            old_q = cards[ci].cell_real[cell]
            new_q = rng.choice(pool)
            if new_q in real_sets[ci]:
                continue

            cards[ci].cell_real[cell] = new_q
            real_sets[ci].remove(old_q)
            real_sets[ci].add(new_q)
            if is_l1:
                l1_sets[ci].remove(old_q)
                l1_sets[ci].add(new_q)

            new_e = real_energy()
            temp = 0.8 * (1.0 - step / iterations) + 0.01
            if new_e <= cur_e or rng.random() < math.exp((cur_e - new_e) / temp):
                cur_e = new_e
            else:
                cards[ci].cell_real[cell] = old_q
                real_sets[ci].remove(new_q)
                real_sets[ci].add(old_q)
                if is_l1:
                    l1_sets[ci].remove(new_q)
                    l1_sets[ci].add(old_q)

    # --- Local search optimization for DECOY quotes ---
    if num_cards > 1 and num_decoy > decoy_per_card:
        decoy_sets = [set(c.cell_decoy.values()) for c in cards]
        all_sources = sorted({d.source for d in decoy_quotes})
        source_totals = Counter(d.source for d in decoy_quotes)
        target_per_source = {
            src: decoy_per_card * (source_totals[src] / num_decoy) for src in all_sources
        }

        def decoy_energy() -> float:
            max_ov = 0
            sum_ov_sq = 0
            for a in range(num_cards):
                sa = decoy_sets[a]
                for b in range(a + 1, num_cards):
                    ov = len(sa & decoy_sets[b])
                    if ov > max_ov:
                        max_ov = ov
                    sum_ov_sq += ov * ov

            counts = Counter()
            for s in decoy_sets:
                counts.update(s)
            mean_u = (num_cards * decoy_per_card) / num_decoy
            usage_var = sum((counts[d] - mean_u) ** 2 for d in range(num_decoy))

            source_pen = 0.0
            for s in decoy_sets:
                sc = Counter(decoy_quotes[d].source for d in s)
                for src in all_sources:
                    source_pen += (sc[src] - target_per_source[src]) ** 2

            return 4.0 * (max_ov ** 2) + 1.0 * sum_ov_sq + 2.5 * usage_var + 3.0 * source_pen

        cur_de = decoy_energy()
        iterations = 5000
        for step in range(iterations):
            ci = rng.randrange(num_cards)
            cell = rng.choice(cards[ci].topology.decoy_cells)
            old_d = cards[ci].cell_decoy[cell]
            new_d = rng.randrange(num_decoy)
            if new_d in decoy_sets[ci]:
                continue

            cards[ci].cell_decoy[cell] = new_d
            decoy_sets[ci].remove(old_d)
            decoy_sets[ci].add(new_d)

            new_de = decoy_energy()
            temp = 0.6 * (1.0 - step / iterations) + 0.01
            if new_de <= cur_de or rng.random() < math.exp((cur_de - new_de) / temp):
                cur_de = new_de
            else:
                cards[ci].cell_decoy[cell] = old_d
                decoy_sets[ci].remove(new_d)
                decoy_sets[ci].add(old_d)

    # Shuffle filler & decoy cell placements on each card
    for c in cards:
        topo = c.topology
        f_vals = [c.cell_real[cell] for cell in topo.filler_cells]
        rng.shuffle(f_vals)
        for cell, val in zip(topo.filler_cells, f_vals):
            c.cell_real[cell] = val
        d_vals = [c.cell_decoy[cell] for cell in topo.decoy_cells]
        rng.shuffle(d_vals)
        for cell, val in zip(topo.decoy_cells, d_vals):
            c.cell_decoy[cell] = val

    return cards


# ---------------------------------------------------------------------------
# Stage 4: Independent Speech-Playback Verification Simulator
# ---------------------------------------------------------------------------


@dataclass
class LineWin:
    step: int
    quote: RealQuote
    line_name: str


@dataclass
class CardSimResult:
    card_id: int
    wins: list[LineWin]
    near_miss_6_lines: list[str]
    near_miss_5_lines: list[str]
    marks_at_quartiles: dict[str, int]
    total_marked: int


def simulate_and_verify(
    cards: list[GeneratedCard],
    real_quotes: list[RealQuote],
    decoy_quotes: list[DecoyQuote],
) -> list[CardSimResult]:
    t0 = real_quotes[0].timeline
    t1 = real_quotes[-1].timeline
    q_targets = {
        "25%": t0 + 0.25 * (t1 - t0),
        "50%": t0 + 0.50 * (t1 - t0),
        "75%": t0 + 0.75 * (t1 - t0),
        "100%": t1,
    }

    results: list[CardSimResult] = []
    for card in cards:
        grid = card.grid_texts(real_quotes, decoy_quotes)
        flat = [grid[r][c] for r in range(GRID_SIZE) for c in range(GRID_SIZE)]
        if len(set(flat)) != NUM_CELLS:
            raise AssertionError(f"Card #{card.card_id} contains duplicate quotes!")

        text_to_cell = {text: idx for idx, text in enumerate(flat)}
        marked = 0
        completed_lines: set[int] = set()
        wins: list[LineWin] = []
        marks_at_q: dict[str, int] = {}

        for step, rq in enumerate(real_quotes):
            cell = text_to_cell.get(rq.text)
            if cell is not None:
                marked |= 1 << cell
                for li, (lname, _, _) in enumerate(LINES):
                    if li not in completed_lines and (marked & LINE_MASKS[li]) == LINE_MASKS[li]:
                        completed_lines.add(li)
                        wins.append(LineWin(step=step, quote=rq, line_name=lname))

            for label, target_tl in q_targets.items():
                if rq.timeline <= target_tl:
                    marks_at_q[label] = marked.bit_count()

        for label in ("25%", "50%", "75%", "100%"):
            marks_at_q.setdefault(label, 0)

        if len(wins) != 2:
            raise AssertionError(
                f"Card #{card.card_id} completed {len(wins)} lines instead of 2: {wins}"
            )
        if wins[0].quote.timeline >= wins[1].quote.timeline:
            raise AssertionError(
                f"Card #{card.card_id} backup win did not occur strictly after primary win: {wins}"
            )

        near6 = [
            lname
            for li, (lname, _, _) in enumerate(LINES)
            if li not in completed_lines and (marked & LINE_MASKS[li]).bit_count() == GRID_SIZE - 1
        ]
        near5 = [
            lname
            for li, (lname, _, _) in enumerate(LINES)
            if li not in completed_lines and (marked & LINE_MASKS[li]).bit_count() == GRID_SIZE - 2
        ]

        results.append(
            CardSimResult(
                card_id=card.card_id,
                wins=wins,
                near_miss_6_lines=near6,
                near_miss_5_lines=near5,
                marks_at_quartiles=marks_at_q,
                total_marked=marked.bit_count(),
            )
        )

    return results


# ---------------------------------------------------------------------------
# Host Cheat Sheet / Validation Report
# ---------------------------------------------------------------------------


def render_host_guide(
    meta: dict[str, Any],
    cards: list[GeneratedCard],
    sim_results: list[CardSimResult],
    real_quotes: list[RealQuote],
    decoy_quotes: list[DecoyQuote],
    timeline_mode: str,
    winner_indices: list[int],
    backup_indices: list[int],
    seed: int,
) -> str:
    decoy_per_card = len(cards[0].topology.decoy_cells)
    real_per_card = NUM_CELLS - decoy_per_card

    lines: list[str] = []
    lines.append("=" * 84)
    lines.append(
        f"NEUJAHRSBINGO {meta['old_year']}/{meta['new_year']} (7x7) - HOST GUIDE & VALIDATION REPORT"
    )
    lines.append("=" * 84)
    lines.append(
        f"Seed: {seed} | Cards: {len(cards)} | Grid: 7x7 ({real_per_card} real + {decoy_per_card} decoy)"
    )
    lines.append(
        f"Pools: {len(real_quotes)} real quotes, {len(decoy_quotes)} decoy quotes "
        f"(timeline mode: {timeline_mode})"
    )
    lines.append("")

    # --- 1. Fairness & Win Timeline ---
    first_wins = [r.wins[0] for r in sim_results]
    min_w = min(first_wins, key=lambda w: w.quote.timeline)
    max_w = max(first_wins, key=lambda w: w.quote.timeline)
    lines.append("1. FAIRNESS & WIN TIMELINE")
    lines.append("-" * 84)
    if timeline_mode == "time":
        spread = f"{int(max_w.quote.timeline - min_w.quote.timeline)}s"
    elif timeline_mode == "pos":
        spread = f"{(max_w.quote.timeline - min_w.quote.timeline) * 100:.1f}% of speech"
    else:
        spread = f"{int(max_w.quote.timeline - min_w.quote.timeline)} quotes"

    lines.append(
        f"Fastest win window: {format_position(min_w.quote, timeline_mode)} .. "
        f"{format_position(max_w.quote, timeline_mode)}  (spread: {spread})"
    )
    lines.append(
        "Eligible primary triggers: "
        + ", ".join(format_position(real_quotes[i], timeline_mode) for i in winner_indices)
    )
    lines.append(
        "Eligible backup triggers:  "
        + ", ".join(format_position(real_quotes[i], timeline_mode) for i in backup_indices)
    )
    lines.append("")

    events: list[tuple[int, str, int, LineWin]] = []
    for res in sim_results:
        events.append((res.wins[0].step, "PRIMARY", res.card_id, res.wins[0]))
        events.append((res.wins[1].step, "BACKUP ", res.card_id, res.wins[1]))
    events.sort(key=lambda e: (e[0], 0 if e[1] == "PRIMARY" else 1, e[2]))

    for _, kind, cid, win in events:
        t_str = format_position(win.quote, timeline_mode)
        lines.append(
            f"  {t_str:14s} | Card #{cid} | {kind} ({win.line_name:11s}) -> \"{win.quote.text}\""
        )
    lines.append("")

    # --- 2. Pacing & Near-Miss Suspense ---
    lines.append("2. PACING & NEAR-MISS SUSPENSE")
    lines.append("-" * 84)
    lines.append(
        f"{'Card':<6} {'25%':>5} {'50%':>5} {'75%':>5} {'100%':>5} | "
        f"{'6/7 Lines':>9} {'5/7 Lines':>9} | Primary / Backup"
    )
    for res in sim_results:
        q = res.marks_at_quartiles
        lines.append(
            f"#{res.card_id:<5} {q['25%']:>5} {q['50%']:>5} {q['75%']:>5} {q['100%']:>5} | "
            f"{len(res.near_miss_6_lines):>6}/14 {len(res.near_miss_5_lines):>6}/14 | "
            f"{res.wins[0].line_name} / {res.wins[1].line_name}"
        )
    lines.append("")

    # --- 3. Pairwise Overlap Matrix ---
    lines.append("3. PAIRWISE OVERLAP MATRIX (shared quotes out of 49: real+decoy)")
    lines.append("-" * 84)
    header = "       " + "".join(f"{'#' + str(c.card_id):>11}" for c in cards)
    lines.append(header)
    all_totals: list[int] = []
    all_reals: list[int] = []
    all_decoys: list[int] = []
    for i, ci in enumerate(cards):
        row_str = f"#{ci.card_id:<6}"
        for j, cj in enumerate(cards):
            if i == j:
                row_str += f"{'---':>11}"
            else:
                r_ov = len(ci.real_set & cj.real_set)
                d_ov = len(ci.decoy_set & cj.decoy_set)
                tot = r_ov + d_ov
                if i < j:
                    all_reals.append(r_ov)
                    all_decoys.append(d_ov)
                    all_totals.append(tot)
                row_str += f"{f'{tot} ({r_ov}+{d_ov})':>11}"
        lines.append(row_str)
    if all_totals:
        lines.append(
            f"Average overlap: {sum(all_totals)/len(all_totals):.1f}/49 "
            f"(real: {sum(all_reals)/len(all_reals):.1f}/{real_per_card}, "
            f"decoy: {sum(all_decoys)/len(all_decoys):.1f}/{decoy_per_card}) | "
            f"Max overlap: {max(all_totals)}/49"
        )
    lines.append("")

    # --- 4. Per-Card Breakdown ---
    lines.append("4. PER-CARD BREAKDOWN")
    lines.append("-" * 84)
    lines.append(
        "Legend: P=Primary, W=Primary trigger, B=Backup, L=Backup trigger, *=P&B intersection, R=Real filler, .=Decoy"
    )
    lines.append("")
    for card, res in zip(cards, sim_results):
        topo = card.topology
        p_cells = set(LINES[topo.primary_line_idx][2])
        b_cells = set(LINES[topo.backup_line_idx][2])
        d_cells = set(topo.decoy_cells)

        lines.append(
            f"--- Card #{card.card_id} | Primary: {res.wins[0].line_name} ({format_position(res.wins[0].quote, timeline_mode)}) "
            f"| Backup: {res.wins[1].line_name} ({format_position(res.wins[1].quote, timeline_mode)}) "
            f"| 6/7: {len(res.near_miss_6_lines)}, 5/7: {len(res.near_miss_5_lines)} ---"
        )
        for r in range(GRID_SIZE):
            sym_row: list[str] = []
            for c in range(GRID_SIZE):
                cell = r * GRID_SIZE + c
                if cell == topo.primary_trigger_cell:
                    sym = "W"
                elif cell == topo.backup_trigger_cell:
                    sym = "L"
                elif cell in p_cells and cell in b_cells:
                    sym = "*"
                elif cell in p_cells:
                    sym = "P"
                elif cell in b_cells:
                    sym = "B"
                elif cell in d_cells:
                    sym = "."
                else:
                    sym = "R"
                sym_row.append(sym)
            lines.append("  " + " ".join(sym_row))

        p_quotes = [real_quotes[card.cell_real[cell]] for cell in LINES[topo.primary_line_idx][2]]
        b_quotes = [real_quotes[card.cell_real[cell]] for cell in LINES[topo.backup_line_idx][2]]
        lines.append("  Primary line quotes:")
        for rq in sorted(p_quotes, key=lambda q: q.idx):
            mark = " <-- WIN TRIGGER" if rq.idx == card.primary_trigger_q else ""
            lines.append(f"    {format_position(rq, timeline_mode):14s} {rq.text}{mark}")
        lines.append("  Backup line quotes:")
        for rq in sorted(b_quotes, key=lambda q: q.idx):
            mark = " <-- BACKUP TRIGGER" if rq.idx == card.backup_trigger_q else ""
            lines.append(f"    {format_position(rq, timeline_mode):14s} {rq.text}{mark}")
        src_counts = Counter(decoy_quotes[d].source for d in card.decoy_set)
        lines.append(
            "  Decoy sources: "
            + ", ".join(f"{src}: {cnt}" for src, cnt in sorted(src_counts.items()))
        )
        lines.append("")

    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Printable A4 7x7 LaTeX Renderer
# ---------------------------------------------------------------------------


def escape_latex(text: str) -> str:
    replacements = {
        "\\": r"\textbackslash{}",
        "&": r"\&",
        "%": r"\%",
        "$": r"\$",
        "#": r"\#",
        "_": r"\_",
        "{": r"\{",
        "}": r"\}",
        "~": r"\textasciitilde{}",
        "^": r"\textasciicircum{}",
    }
    return "".join(replacements.get(ch, ch) for ch in text)


def format_guest_credits(
    meta: dict[str, Any],
    cards: list[GeneratedCard],
    decoy_quotes: list[DecoyQuote],
) -> str:
    override = meta.get("guest_credits")
    if override:
        return str(override)

    # Preserve order of appearance for sources actually used, merging identical
    # "Author (Sub1)" + "Author (Sub2)" into "Author (Sub1, Sub2)".
    used_decoy_ids = {d for card in cards for d in card.decoy_set}
    raw_sources: list[str] = []
    for dq in decoy_quotes:
        if dq.idx in used_decoy_ids and dq.source and dq.source not in raw_sources:
            raw_sources.append(dq.source)

    paren_re = re.compile(r"^(.+?)\s*\(([^()]+)\)\s*$")
    grouped: list[tuple[str, list[str] | None]] = []
    prefix_to_idx: dict[str, int] = {}

    for src in raw_sources:
        m = paren_re.match(src)
        if m:
            prefix, detail = m.group(1).strip(), m.group(2).strip()
            if prefix in prefix_to_idx:
                details = grouped[prefix_to_idx[prefix]][1]
                if details is not None and detail not in details:
                    details.append(detail)
            else:
                prefix_to_idx[prefix] = len(grouped)
                grouped.append((prefix, [detail]))
        else:
            grouped.append((src, None))

    sources = [
        f"{prefix} ({', '.join(details)})" if details is not None else prefix
        for prefix, details in grouped
    ]

    if not sources:
        return ""
    if len(sources) == 1:
        return f"Mit Gastbeiträgen von {sources[0]}."
    return f"Mit Gastbeiträgen von {', '.join(sources[:-1])} sowie {sources[-1]}."


def cell_size_cmd(text: str) -> str:
    """Auto-scale cell font for crisp 7x7 readability, accounting for long German compounds."""
    n = len(text)
    max_word = max((len(w) for w in text.replace("-", " ").split()), default=0)
    if n > 30 or max_word >= 19:
        return r"\scriptsize"
    if n > 19 or max_word >= 14:
        return r"\footnotesize"
    return r"\small"


def render_board_latex(grid: list[list[str]]) -> str:
    col_spec = "|" + "|".join("c" for _ in range(GRID_SIZE)) + "|"
    lines = [
        r"\begin{center}",
        r"\arrayrulecolor{gridborder}",
        r"\setlength{\arrayrulewidth}{0.65pt}",
        r"\setlength{\tabcolsep}{2.5pt}",
        f"\\begin{{tabular}}{{{col_spec}}}",
    ]
    for r, row in enumerate(grid):
        lines.append(r"\hline")
        cells = []
        for c, quote in enumerate(row):
            cmd = cell_size_cmd(quote)
            escaped = escape_latex(quote)
            if r == GRID_SIZE // 2 and c == GRID_SIZE // 2:
                # Subtle tint on the center square (connects row, column, and both diagonals)
                cells.append(f"\\cellcolor{{centerbg}}\\bingoCell{{{cmd}}}{{{escaped}}}")
            else:
                cells.append(f"\\bingoCell{{{cmd}}}{{{escaped}}}")
        lines.append("    " + " &\n    ".join(cells) + r" \\")
    lines.append(r"\hline")
    lines.append(r"\end{tabular}")
    lines.append(r"\end{center}")
    return "\n".join(lines)


def render_document(
    meta: dict[str, Any],
    cards: list[GeneratedCard],
    real_quotes: list[RealQuote],
    decoy_quotes: list[DecoyQuote],
) -> str:
    old_year = meta["old_year"]
    new_year = meta["new_year"]
    chancellor = meta["chancellor"]
    video_url = meta.get("video_url") or ""
    guest_credits = format_guest_credits(meta, cards, decoy_quotes)

    if video_url:
        speech_ref = f"\\href{{{video_url}}}{{Neujahrsansprache {old_year}/{new_year}}}"
    else:
        speech_ref = f"Neujahrsansprache {old_year}/{new_year}"

    credits_block = ""
    if guest_credits:
        credits_block = (
            "    \\vspace{0.08cm}\n"
            "    \\begin{center}\n"
            f"    {{\\scriptsize\\color{{mutedtext}} {escape_latex(guest_credits)}}}\n"
            "    \\end{center}\n"
        )

    preamble = rf"""\documentclass[a4paper,10pt]{{article}}
\usepackage[T1]{{fontenc}}
\usepackage[utf8]{{inputenc}}
\usepackage[ngerman]{{babel}}
\usepackage[scaled=0.95]{{helvet}}
\renewcommand{{\familydefault}}{{\sfdefault}}
\usepackage{{graphicx}}
\usepackage[a4paper, top=10mm, bottom=10mm, left=9mm, right=9mm]{{geometry}}
\usepackage{{array}}
\usepackage{{xcolor}}
\usepackage{{colortbl}}
\usepackage[colorlinks=true, urlcolor=accent, linkcolor=accent]{{hyperref}}
\pagestyle{{empty}}

\definecolor{{accent}}{{HTML}}{{1B365D}}
\definecolor{{gridborder}}{{HTML}}{{2B3A4A}}
\definecolor{{centerbg}}{{HTML}}{{F0F4F8}}
\definecolor{{mutedtext}}{{HTML}}{{555555}}
\definecolor{{footertext}}{{HTML}}{{8A8A8A}}

\newcommand{{\bingoHeader}}{{%
    \begin{{center}}
        {{\Huge\bfseries\color{{accent}} Frohes Neues Jahr {new_year}!}}
    \end{{center}}
    \vspace{{-0.35cm}}
    \noindent\hspace{{0.6cm}}\includegraphics[width=3.2cm]{{fireworks.jpg}}\hfill\includegraphics[width=3.2cm]{{fireworks.jpg}}\hspace{{0.6cm}}

    \vspace{{-3.2cm}}
    \begin{{center}}
        {{\large Ben\"otigtes Material:\\[0.2em]
        \textbf{{{speech_ref}}}\\[0.2em]
        {escape_latex(chancellor)}.}}
    \end{{center}}

    \vspace{{0.25cm}}
    \begin{{center}}
        Sobald Du \textbf{{sieben}} Zitate in einer Zeile, Spalte oder Diagonale erkannt hast,\\
        rufe laut und vernehmlich \textbf{{\glqq{{}}Bingo!\grqq{{}}}}
    \end{{center}}
{credits_block}
    \vspace{{0.15cm}}
}}

\newcommand{{\bingoCell}}[2]{{%
\begin{{minipage}}[c][2.80cm][c]{{2.48cm}}
\centering
\hspace{{0pt}}#1#2
\end{{minipage}}%
}}

\begin{{document}}
"""

    pages: list[str] = []
    for card in cards:
        grid = card.grid_texts(real_quotes, decoy_quotes)
        footer = (
            "\\vfill\n"
            "\\begin{center}\n"
            f"{{\\scriptsize\\color{{footertext}} Karte \\#{card.card_id} \\textperiodcentered\\ "
            f"Neujahrsbingo {old_year}/{new_year}}}\n"
            "\\end{center}"
        )
        page = (
            f"% --- Card #{card.card_id} ---\n"
            f"\\bingoHeader{{}}\n"
            f"{render_board_latex(grid)}\n"
            f"{footer}"
        )
        pages.append(page)

    body = "\n\\newpage\n\n".join(pages)
    return f"{preamble}\n{body}\n\\end{{document}}\n"


# ---------------------------------------------------------------------------
# Printable A4 7x7 HTML/CSS Renderer (headless Chrome/Edge -> PDF)
# ---------------------------------------------------------------------------


FIREWORK_SVG = """<svg class="firework" viewBox="0 0 120 120" xmlns="http://www.w3.org/2000/svg" aria-hidden="true">
  <g stroke="#1B365D" stroke-width="2.2" stroke-linecap="round" fill="none">
    <line x1="60" y1="12" x2="60" y2="34"/>
    <line x1="60" y1="86" x2="60" y2="108"/>
    <line x1="12" y1="60" x2="34" y2="60"/>
    <line x1="86" y1="60" x2="108" y2="60"/>
    <line x1="26" y1="26" x2="42" y2="42"/>
    <line x1="78" y1="78" x2="94" y2="94"/>
    <line x1="94" y1="26" x2="78" y2="42"/>
    <line x1="42" y1="78" x2="26" y2="94"/>
  </g>
  <g stroke="#B8860B" stroke-width="1.8" stroke-linecap="round" fill="none">
    <line x1="60" y1="24" x2="60" y2="44" transform="rotate(22.5 60 60)"/>
    <line x1="60" y1="24" x2="60" y2="44" transform="rotate(67.5 60 60)"/>
    <line x1="60" y1="24" x2="60" y2="44" transform="rotate(112.5 60 60)"/>
    <line x1="60" y1="24" x2="60" y2="44" transform="rotate(157.5 60 60)"/>
    <line x1="60" y1="24" x2="60" y2="44" transform="rotate(202.5 60 60)"/>
    <line x1="60" y1="24" x2="60" y2="44" transform="rotate(247.5 60 60)"/>
    <line x1="60" y1="24" x2="60" y2="44" transform="rotate(292.5 60 60)"/>
    <line x1="60" y1="24" x2="60" y2="44" transform="rotate(337.5 60 60)"/>
  </g>
  <circle cx="60" cy="60" r="5" fill="#B8860B"/>
  <circle cx="24" cy="45" r="2.2" fill="#B8860B"/>
  <circle cx="96" cy="44" r="2.2" fill="#B8860B"/>
  <circle cx="43" cy="96" r="2" fill="#1B365D"/>
  <circle cx="82" cy="18" r="2" fill="#1B365D"/>
  <polygon points="100,82 102,87 107,89 102,91 100,96 98,91 93,89 98,87" fill="#B8860B"/>
  <polygon points="20,76 21.5,80 25.5,81.5 21.5,83 20,87 18.5,83 14.5,81.5 18.5,80" fill="#1B365D"/>
</svg>"""

CENTER_STAR_SVG = """<svg class="center-star" viewBox="0 0 100 100" xmlns="http://www.w3.org/2000/svg" aria-hidden="true">
  <polygon points="50,6 61,36 93,36 67,55 77,86 50,67 23,86 33,55 7,36 39,36" fill="#1B365D"/>
</svg>"""


class GermanHyphenator:
    """Liang TeX hyphenator using MiKTeX's UTF-8 hyph-de-1996.pat.txt patterns."""

    _WORD_RE = re.compile(r"[A-Za-zÄÖÜäöüß]+")

    def __init__(self, pat_path: Path | None = None) -> None:
        self.patterns: dict[str, tuple[int, ...]] = {}
        self.max_len = 0
        if pat_path is None:
            local_app = os.environ.get("LOCALAPPDATA", "")
            cand = (
                Path(local_app)
                / "Programs"
                / "MiKTeX"
                / "tex"
                / "generic"
                / "hyph-utf8"
                / "patterns"
                / "txt"
                / "hyph-de-1996.pat.txt"
            )
            if cand.exists():
                pat_path = cand
        if pat_path and pat_path.exists():
            for line in pat_path.read_text(encoding="utf-8").splitlines():
                pat = line.strip()
                if not pat:
                    continue
                chars: list[str] = []
                nums: list[int] = [0]
                for ch in pat:
                    if ch.isdigit():
                        nums[-1] = int(ch)
                    else:
                        chars.append(ch)
                        nums.append(0)
                key = "".join(chars)
                self.patterns[key] = tuple(nums)
                if len(key) > self.max_len:
                    self.max_len = len(key)

    def hyphenate_word(
        self, word: str, min_left: int = 3, min_right: int = 3, min_len: int = 13
    ) -> str:
        # Only hyphenate words of length >= min_len that might exceed a 7x7 cell width
        if not self.patterns or len(word) < min_len:
            return word
        w = "." + word.lower() + "."
        points = [0] * (len(w) + 1)
        for i in range(len(w)):
            for length in range(1, min(self.max_len, len(w) - i) + 1):
                pat = self.patterns.get(w[i : i + length])
                if pat is not None:
                    for k, val in enumerate(pat):
                        if val > points[i + k]:
                            points[i + k] = val
        out: list[str] = []
        for idx, ch in enumerate(word):
            if idx >= min_left and (len(word) - idx) >= min_right and (points[idx + 1] % 2 == 1):
                out.append("\u00ad")
            out.append(ch)
        return "".join(out)

    def hyphenate_text(self, text: str, min_len: int = 13) -> str:
        if not self.patterns:
            return text
        return self._WORD_RE.sub(
            lambda m: self.hyphenate_word(m.group(0), min_len=min_len), text
        )


def escape_html(text: str) -> str:
    return (
        text.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
    )


def html_cell_class(text: str) -> str:
    n = len(text)
    if n > 36:
        return "cell-text size-xs"
    if n > 22:
        return "cell-text size-sm"
    return "cell-text size-md"


def render_html_document(
    meta: dict[str, Any],
    cards: list[GeneratedCard],
    real_quotes: list[RealQuote],
    decoy_quotes: list[DecoyQuote],
    timeline_mode: str = "pos",
    debug_marks: bool = False,
) -> str:
    old_year = meta["old_year"]
    new_year = meta["new_year"]
    chancellor = escape_html(meta["chancellor"])
    video_url = meta.get("video_url") or ""
    guest_credits = format_guest_credits(meta, cards, decoy_quotes)
    hyphenator = GermanHyphenator()

    if video_url:
        speech_html = (
            f'<a href="{escape_html(video_url)}">Neujahrsansprache {old_year}/{new_year}</a>'
        )
    else:
        speech_html = f"Neujahrsansprache {old_year}/{new_year}"

    credits_html = (
        f'<p class="credits">{escape_html(guest_credits)}</p>' if guest_credits else ""
    )
    debug_legend_html = (
        '<p class="debug-legend">'
        '<span class="leg leg-win">WIN / ★ WIN = schnellste Gewinnlinie</span> &middot; '
        '<span class="leg leg-bkp">BKP / ★ BKP = Backup-Linie</span> &middot; '
        '<span class="leg leg-real">REAL = echtes Zitat (% der Rede)</span> &middot; '
        '<span class="leg leg-decoy">DECOY = Fake-Zitat</span>'
        "</p>"
        if debug_marks
        else ""
    )

    page_blocks: list[str] = []
    for card in cards:
        grid = card.grid_texts(real_quotes, decoy_quotes)
        topo = card.topology
        p_cells = set(LINES[topo.primary_line_idx][2])
        b_cells = set(LINES[topo.backup_line_idx][2])
        cell_divs: list[str] = []
        for r, row in enumerate(grid):
            for c, quote in enumerate(row):
                cell_idx = r * GRID_SIZE + c
                is_center = r == GRID_SIZE // 2 and c == GRID_SIZE // 2
                cls_parts = ["cell"]
                if is_center:
                    cls_parts.append("center-cell")
                badge_html = ""
                if debug_marks:
                    if cell_idx in card.cell_decoy:
                        cls_parts.append("dbg-decoy")
                        badge_html = '<span class="dbg-badge dbg-badge-decoy">DECOY</span>'
                    else:
                        rq = real_quotes[card.cell_real[cell_idx]]
                        if timeline_mode == "time" and rq.time_sec is not None:
                            mm, ss = divmod(rq.time_sec, 60)
                            pos_tag = f"{mm:02d}:{ss:02d}"
                        elif timeline_mode == "pos" and rq.pos is not None:
                            pos_tag = f"{rq.pos * 100:.0f}%"
                        else:
                            pos_tag = f"#{rq.idx + 1}"

                        if cell_idx == topo.primary_trigger_cell:
                            cls_parts.append("dbg-win-trigger")
                            badge_html = f'<span class="dbg-badge dbg-badge-win-trig">&#9733; WIN &middot; {pos_tag}</span>'
                        elif cell_idx == topo.backup_trigger_cell:
                            cls_parts.append("dbg-bkp-trigger")
                            badge_html = f'<span class="dbg-badge dbg-badge-bkp-trig">&#9733; BKP &middot; {pos_tag}</span>'
                        elif cell_idx in p_cells and cell_idx in b_cells:
                            cls_parts.append("dbg-both")
                            badge_html = f'<span class="dbg-badge dbg-badge-both">W+B &middot; {pos_tag}</span>'
                        elif cell_idx in p_cells:
                            cls_parts.append("dbg-win")
                            badge_html = f'<span class="dbg-badge dbg-badge-win">WIN &middot; {pos_tag}</span>'
                        elif cell_idx in b_cells:
                            cls_parts.append("dbg-bkp")
                            badge_html = f'<span class="dbg-badge dbg-badge-bkp">BKP &middot; {pos_tag}</span>'
                        else:
                            cls_parts.append("dbg-real")
                            badge_html = f'<span class="dbg-badge dbg-badge-real">REAL &middot; {pos_tag}</span>'

                cls = " ".join(cls_parts)
                star = CENTER_STAR_SVG if is_center else ""
                t_cls = html_cell_class(quote)
                hyph_quote = escape_html(hyphenator.hyphenate_text(quote)).replace("\u00ad", "&shy;")
                cell_divs.append(
                    f'      <div class="{cls}">{star}{badge_html}<span class="{t_cls}">{hyph_quote}</span></div>'
                )
        grid_html = "\n".join(cell_divs)
        page_blocks.append(
            f"""  <section class="page">
    <header class="card-header">
      <div class="header-row">
        {FIREWORK_SVG}
        <div class="header-center">
          <h1>Frohes Neues Jahr {new_year}!</h1>
          <p class="material">
            Benötigtes Material:<br>
            <strong>{speech_html}</strong><br>
            {chancellor}.
          </p>
        </div>
        {FIREWORK_SVG}
      </div>
      <p class="rules">
        Sobald Du <strong>sieben</strong> Zitate in einer Zeile, Spalte oder Diagonale erkannt hast,<br>
        rufe laut und vernehmlich <strong>„Bingo!“</strong>
      </p>
    </header>

    <div class="bingo-grid">
{grid_html}
    </div>

    <footer class="card-footer">
      {debug_legend_html}
      {credits_html}
      <p class="card-id">
        Karte #{card.card_id} &middot; Neujahrsbingo {old_year}/{new_year}
      </p>
    </footer>
  </section>"""
        )

    pages_html = "\n\n".join(page_blocks)

    return f"""<!DOCTYPE html>
<html lang="de">
<head>
<meta charset="utf-8">
<title>Neujahrsbingo {old_year}/{new_year}</title>
<style>
  @page {{
    size: A4 portrait;
    margin: 10mm 9mm;
  }}

  * {{
    box-sizing: border-box;
    margin: 0;
    padding: 0;
  }}

  html, body {{
    font-family: "Segoe UI", "Helvetica Neue", Arial, sans-serif;
    color: #1A2332;
    background: #FFFFFF;
    -webkit-print-color-adjust: exact;
    print-color-adjust: exact;
  }}

  .page {{
    width: 192mm;
    height: 277mm;
    margin: 0 auto;
    display: flex;
    flex-direction: column;
    justify-content: space-between;
    break-after: page;
    page-break-after: always;
  }}

  .page:last-child {{
    break-after: auto;
    page-break-after: auto;
  }}

  .card-header {{
    text-align: center;
    padding-bottom: 2mm;
  }}

  .header-row {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 4mm;
    margin-bottom: 2mm;
  }}

  .firework {{
    width: 26mm;
    height: 26mm;
    flex: 0 0 26mm;
  }}

  .header-center {{
    flex: 1;
  }}

  .header-center h1 {{
    font-size: 23pt;
    font-weight: 800;
    color: #1B365D;
    letter-spacing: -0.02em;
    line-height: 1.15;
    margin-bottom: 2mm;
  }}

  .material {{
    font-size: 10.8pt;
    line-height: 1.35;
    color: #263445;
  }}

  .material a {{
    color: #1B365D;
    text-decoration: none;
    border-bottom: 0.3mm solid #1B365D;
  }}

  .rules {{
    font-size: 9.8pt;
    line-height: 1.32;
    color: #1F2D3D;
    max-width: 165mm;
    margin: 0 auto;
    padding-top: 1.8mm;
    border-top: 0.35mm solid #D7E0EA;
  }}

  .bingo-grid {{
    display: grid;
    grid-template-columns: repeat(7, 1fr);
    grid-template-rows: repeat(7, 1fr);
    width: 192mm;
    height: 200mm;
    border: 0.65mm solid #1B365D;
    border-radius: 2.5mm;
    overflow: hidden;
    background: #FFFFFF;
  }}

  .cell {{
    position: relative;
    display: flex;
    align-items: center;
    justify-content: center;
    text-align: center;
    padding: 1.6mm 2.0mm;
    border-right: 0.3mm solid #9AA9BA;
    border-bottom: 0.3mm solid #9AA9BA;
    overflow: hidden;
  }}

  .cell:nth-child(7n) {{
    border-right: none;
  }}

  .cell:nth-child(n+43) {{
    border-bottom: none;
  }}

  .center-cell {{
    background: #EEF3F8;
  }}

  .center-star {{
    position: absolute;
    width: 17mm;
    height: 17mm;
    opacity: 0.08;
    pointer-events: none;
  }}

  .cell-text {{
    position: relative;
    z-index: 1;
    display: block;
    width: 100%;
    line-height: 1.20;
    font-weight: 500;
    color: #162230;
    hyphens: manual;
    -webkit-hyphens: manual;
    overflow-wrap: normal;
    word-break: normal;
  }}

  .size-md {{ font-size: 10.6pt; }}
  .size-sm {{ font-size: 9.8pt; }}
  .size-xs {{ font-size: 9.0pt; }}

  .card-footer {{
    text-align: center;
    padding-top: 2mm;
  }}

  .credits {{
    font-size: 7.3pt;
    line-height: 1.28;
    color: #5C6B7A;
    max-width: 186mm;
    margin: 0 auto 1.4mm auto;
  }}

  .card-id {{
    font-size: 7.5pt;
    color: #8A96A3;
    letter-spacing: 0.02em;
  }}

  /* Debug / verification mode styling */
  .dbg-decoy {{ background: #FDECEC !important; }}
  .dbg-real {{ background: #F1F8F1 !important; }}
  .dbg-win {{ background: #D8F3DC !important; }}
  .dbg-win-trigger {{ background: #B7E4C7 !important; }}
  .dbg-bkp {{ background: #E0F2FE !important; }}
  .dbg-bkp-trigger {{ background: #BAE6FD !important; }}
  .dbg-both {{ background: #CCFBF1 !important; }}

  .dbg-badge {{
    position: absolute;
    top: 0.9mm;
    right: 1.1mm;
    font-size: 5.4pt;
    font-weight: 700;
    letter-spacing: 0.03em;
    padding: 0.25mm 1.0mm;
    border-radius: 1mm;
    line-height: 1.1;
    z-index: 2;
  }}
  .dbg-badge-decoy {{ background: #F9D2D2; color: #9B1C1C; }}
  .dbg-badge-real {{ background: #DCF2DC; color: #1E6B38; }}
  .dbg-badge-win {{ background: #95D5B2; color: #0B4F28; }}
  .dbg-badge-win-trig {{ background: #1B7A43; color: #FFFFFF; }}
  .dbg-badge-bkp {{ background: #93C5FD; color: #1E3A8A; }}
  .dbg-badge-bkp-trig {{ background: #1D4ED8; color: #FFFFFF; }}
  .dbg-badge-both {{ background: #5EEAD4; color: #115E59; }}

  .debug-legend {{
    font-size: 6.8pt;
    margin-bottom: 1.2mm;
    color: #334155;
  }}
  .leg {{ font-weight: 700; padding: 0.2mm 1mm; border-radius: 0.8mm; }}
  .leg-win {{ background: #B7E4C7; color: #0B4F28; }}
  .leg-bkp {{ background: #BAE6FD; color: #1E3A8A; }}
  .leg-real {{ background: #DCF2DC; color: #1E6B38; }}
  .leg-decoy {{ background: #F9D2D2; color: #9B1C1C; }}
</style>
</head>
<body>
{pages_html}

<script>
  // Auto-shrink only when a single long word overflows horizontally or wrapped text overflows vertically
  document.querySelectorAll('.cell').forEach(cell => {{
    const span = cell.querySelector('.cell-text');
    if (!span) return;
    const cs = window.getComputedStyle(cell);
    const padY = parseFloat(cs.paddingTop) + parseFloat(cs.paddingBottom);
    const maxH = cell.clientHeight - padY - 2;
    let size = parseFloat(window.getComputedStyle(span).fontSize);
    const minSize = 6.0;
    while (
      (span.scrollWidth > span.clientWidth + 0.5 || span.scrollHeight > maxH) &&
      size > minSize
    ) {{
      size -= 0.25;
      span.style.fontSize = size + 'px';
    }}
  }});
</script>
</body>
</html>
"""


def render_web_data(
    meta: dict[str, Any],
    cards: list[GeneratedCard],
    real_quotes: list[RealQuote],
    decoy_quotes: list[DecoyQuote],
    seed: int,
) -> dict[str, Any]:
    """
    Build a player-safe JSON payload for the static webapp.
    Intentionally excludes all solver metadata (real/decoy flags, timeline
    positions, winning lines, and triggers) to prevent spoilers.
    """
    hyphenator = GermanHyphenator()
    guest_credits = format_guest_credits(meta, cards, decoy_quotes)

    web_cards: list[dict[str, Any]] = []
    for card in cards:
        grid = card.grid_texts(real_quotes, decoy_quotes)
        cells: list[dict[str, str]] = []
        for row in grid:
            for quote in row:
                cells.append(
                    {
                        "text": quote,
                        "hyph": hyphenator.hyphenate_text(quote, min_len=7),
                    }
                )
        salt = hashlib.sha256(
            f"{seed}:{card.card_id}:neujahrsbingo".encode("utf-8")
        ).hexdigest()[:16]
        valid_lines: list[str] = []
        for _, _, line_cells in LINES:
            if all(cell in card.cell_real for cell in line_cells):
                token = f"{salt}:{','.join(str(c) for c in line_cells)}"
                valid_lines.append(
                    hashlib.sha256(token.encode("utf-8")).hexdigest()[:24]
                )
        valid_lines.sort()

        web_cards.append(
            {
                "id": card.card_id,
                "salt": salt,
                "valid_lines": valid_lines,
                "cells": cells,
            }
        )

    return {
        "version": 1,
        "grid_size": GRID_SIZE,
        "center_cell": CENTER_CELL,
        "seed": seed,
        "meta": {
            "old_year": meta["old_year"],
            "new_year": meta["new_year"],
            "chancellor": meta["chancellor"],
            "video_url": meta.get("video_url") or "",
            "guest_credits": guest_credits,
        },
        "cards": web_cards,
    }


def find_chromium_binary() -> Path | None:
    candidates = [
        Path(r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe"),
        Path(r"C:\Program Files\Microsoft\Edge\Application\msedge.exe"),
        Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe"),
        Path(r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe"),
    ]
    for p in candidates:
        if p.exists():
            return p
    return None


def compile_html_to_pdf(html_path: Path, pdf_path: Path) -> None:
    browser = find_chromium_binary()
    if browser is None:
        raise RuntimeError("Neither Microsoft Edge nor Google Chrome was found for HTML->PDF export.")
    file_url = html_path.resolve().as_uri()
    cmd = [
        str(browser),
        "--headless=new",
        "--disable-gpu",
        "--no-pdf-header-footer",
        f"--print-to-pdf={pdf_path.resolve()}",
        file_url,
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not pdf_path.exists():
        print(res.stdout[-2000:])
        print(res.stderr[-2000:])
        raise SystemExit(f"HTML->PDF export failed (exit {res.returncode})")


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------


def main() -> None:
    project_dir = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(
        description="Generate fair, suspenseful 7x7 Neujahrsbingo cards."
    )
    parser.add_argument(
        "--config",
        type=Path,
        default=project_dir / "config.json",
        help="Path to config.json",
    )
    parser.add_argument("--real", type=Path, default=None, help="Override real_quotes JSON path")
    parser.add_argument("--decoy", type=Path, default=None, help="Override decoy_quotes JSON path")
    parser.add_argument(
        "--speech-text",
        type=Path,
        default=None,
        help="Optional full speech .txt to verify verbatim real quotes and decoy absence",
    )
    parser.add_argument("--cards", type=int, default=None, help="Override number of cards")
    parser.add_argument("--seed", type=int, default=None, help="Override random seed")
    parser.add_argument("--nulls", type=int, default=None, help="Override decoys per card")
    parser.add_argument(
        "--renderer",
        choices=("latex", "html", "both"),
        default="html",
        help="PDF rendering backend: html, latex, or both (default: html)",
    )
    parser.add_argument(
        "--debug-marks",
        action="store_true",
        help="Highlight each cell as DECOY / REAL / WIN / BKP on the HTML PDF for logic verification",
    )
    parser.add_argument("--no-pdf", action="store_true", help="Skip PDF compilation")
    parser.add_argument("--no-host-guide", action="store_true", help="Skip writing host_guide.txt")
    parser.add_argument(
        "--web-dir",
        type=Path,
        default=project_dir / "docs",
        help="Directory for webapp cards.json export (default: ./docs)",
    )
    parser.add_argument(
        "--no-web",
        action="store_true",
        help="Skip exporting player-safe cards.json for the webapp",
    )
    parser.add_argument(
        "--web-only",
        action="store_true",
        help="Only export webapp cards.json (skip HTML/LaTeX/PDF generation)",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=project_dir,
        help="Directory for generated .tex, .pdf, and host_guide.txt",
    )
    args = parser.parse_args()

    meta, settings, real_quotes, decoy_quotes, timeline_mode = load_inputs(
        config_path=args.config,
        real_path_override=args.real,
        decoy_path_override=args.decoy,
        speech_text_path=args.speech_text,
    )

    num_cards = args.cards if args.cards is not None else int(settings.get("num_cards", 6))
    seed = args.seed if args.seed is not None else int(settings.get("seed", 20262027))
    nulls_per_card = (
        args.nulls if args.nulls is not None else int(settings.get("nulls_per_card", 21))
    )
    backup_quotes_count = int(settings.get("backup_quotes_count", 2))
    max_win_spread_pos = float(settings.get("max_win_spread_pos", 0.14))
    max_win_spread_seconds = int(settings.get("max_win_spread_seconds", 60))
    emit_host_guide = (
        False if args.no_host_guide else bool(settings.get("emit_host_guide", True))
    )

    rng = random.Random(seed)

    winner_indices, backup_indices = partition_timeline(
        real_quotes=real_quotes,
        timeline_mode=timeline_mode,
        num_cards=num_cards,
        backup_quotes_count=backup_quotes_count,
        max_win_spread_pos=max_win_spread_pos,
        max_win_spread_seconds=max_win_spread_seconds,
    )

    topologies = build_card_topologies(num_cards, nulls_per_card, rng)
    cards = build_and_optimize_cards(
        topologies=topologies,
        real_quotes=real_quotes,
        decoy_quotes=decoy_quotes,
        winner_indices=winner_indices,
        backup_indices=backup_indices,
        rng=rng,
    )

    sim_results = simulate_and_verify(cards, real_quotes, decoy_quotes)

    out_dir = args.output_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    basename = f"bingo{meta['old_year']}{meta['new_year']}"

    if emit_host_guide:
        guide_path = out_dir / "host_guide.txt"
        guide_text = render_host_guide(
            meta=meta,
            cards=cards,
            sim_results=sim_results,
            real_quotes=real_quotes,
            decoy_quotes=decoy_quotes,
            timeline_mode=timeline_mode,
            winner_indices=winner_indices,
            backup_indices=backup_indices,
            seed=seed,
        )
        guide_path.write_text(guide_text, encoding="utf-8")
        print(f"Wrote {guide_path}")

    if not args.no_web:
        web_dir = args.web_dir.resolve()
        web_dir.mkdir(parents=True, exist_ok=True)
        web_json_path = web_dir / "cards.json"
        web_payload = render_web_data(
            meta=meta,
            cards=cards,
            real_quotes=real_quotes,
            decoy_quotes=decoy_quotes,
            seed=seed,
        )
        web_json_path.write_text(
            json.dumps(web_payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        print(f"Wrote {web_json_path}")

    if args.web_only:
        return

    if args.renderer in ("latex", "both"):
        tex_name = f"{basename}_latex.tex" if args.renderer == "both" else f"{basename}.tex"
        tex_path = out_dir / tex_name
        tex_path.write_text(
            render_document(meta, cards, real_quotes, decoy_quotes), encoding="utf-8"
        )
        print(f"Wrote {tex_path}")

        if not args.no_pdf:
            cmd = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", tex_path.name]
            for run in (1, 2):
                res = subprocess.run(cmd, cwd=out_dir, capture_output=True, text=True)
                if res.returncode != 0:
                    print(res.stdout[-2500:])
                    print(res.stderr[-2500:])
                    raise SystemExit(f"pdflatex failed on pass {run} (exit {res.returncode})")
            print(f"Compiled {tex_path.with_suffix('.pdf')}")

    if args.renderer in ("html", "both"):
        suffix = "_debug" if args.debug_marks else ""
        if args.renderer == "both":
            html_name = f"{basename}_html{suffix}.html"
        else:
            html_name = f"{basename}{suffix}.html"
        html_path = out_dir / html_name
        html_path.write_text(
            render_html_document(
                meta,
                cards,
                real_quotes,
                decoy_quotes,
                timeline_mode=timeline_mode,
                debug_marks=args.debug_marks,
            ),
            encoding="utf-8",
        )
        print(f"Wrote {html_path}")

        if not args.no_pdf:
            pdf_path = html_path.with_suffix(".pdf")
            compile_html_to_pdf(html_path, pdf_path)
            print(f"Compiled {pdf_path}")


if __name__ == "__main__":
    main()
