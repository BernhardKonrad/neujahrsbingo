(() => {
  "use strict";

  const CENTER_STAR_SVG =
    '<svg class="center-star" viewBox="0 0 100 100" xmlns="http://www.w3.org/2000/svg" aria-hidden="true">' +
    '<polygon points="50,6 61,36 93,36 67,55 77,86 50,67 23,86 33,55 7,36 39,36" fill="#1B365D"/>' +
    "</svg>";

  const LONG_PRESS_MS = 320;
  const MOVE_CANCEL_PX = 10;

  // DOM references
  const statusView = document.getElementById("status-view");
  const statusSpinner = document.getElementById("status-spinner");
  const statusMessage = document.getElementById("status-message");

  const startView = document.getElementById("start-view");
  const startTitle = document.getElementById("start-title");
  const startSubtitle = document.getElementById("start-subtitle");
  const startCredits = document.getElementById("start-credits");
  const videoSection = document.getElementById("video-section");
  const videoCardLink = document.getElementById("video-card-link");
  const videoCardTitle = document.getElementById("video-card-title");
  const cardPickerGrid = document.getElementById("card-picker-grid");

  const gameView = document.getElementById("game-view");
  const btnBack = document.getElementById("btn-back");
  const btnReset = document.getElementById("btn-reset");
  const pillCardId = document.getElementById("pill-card-id");
  const pillProgress = document.getElementById("pill-progress");
  const pillBingo = document.getElementById("pill-bingo");
  const boardTitle = document.getElementById("board-title");
  const boardSubtitle = document.getElementById("board-subtitle");
  const bingoGrid = document.getElementById("bingo-grid");
  const boardCredits = document.getElementById("board-credits");
  const boardMeta = document.getElementById("board-meta");

  const peekModal = document.getElementById("peek-modal");
  const peekCoord = document.getElementById("peek-coord");
  const peekStatus = document.getElementById("peek-status");
  const peekQuote = document.getElementById("peek-quote");
  const peekToggle = document.getElementById("peek-toggle");
  const peekClose = document.getElementById("peek-close");

  const bingoModal = document.getElementById("bingo-modal");
  const bingoHeading = document.getElementById("bingo-heading");
  const bingoSubheading = document.getElementById("bingo-subheading");
  const bingoLinesContainer = document.getElementById("bingo-lines-container");
  const bingoFireworksAgain = document.getElementById("bingo-fireworks-again");
  const bingoContinue = document.getElementById("bingo-continue");

  const resetModal = document.getElementById("reset-modal");
  const resetConfirm = document.getElementById("reset-confirm");
  const resetCancel = document.getElementById("reset-cancel");
  const toastEl = document.getElementById("toast");

  // Application state
  let appData = null;
  let winningLines = [];
  let activeCard = null;
  let markedSet = new Set();
  let completedValidLineKeys = new Set();
  let completedDecoyLineKeys = new Set();
  let peekCellIndex = null;
  let fitRaf = null;
  let toastTimer = null;

  // ---------------------------------------------------------------------------
  // Synchronous SHA-256 (works on HTTPS, localhost, and plain HTTP LAN)
  // ---------------------------------------------------------------------------

  const SHA256_K = new Uint32Array([
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
  ]);

  function sha256Hex(asciiStr) {
    const bytes = new TextEncoder().encode(asciiStr);
    const bitLen = bytes.length * 8;
    const totalLen = Math.ceil((bytes.length + 9) / 64) * 64;
    const buf = new Uint8Array(totalLen);
    buf.set(bytes);
    buf[bytes.length] = 0x80;
    const view = new DataView(buf.buffer);
    view.setUint32(totalLen - 8, Math.floor(bitLen / 0x100000000), false);
    view.setUint32(totalLen - 4, bitLen >>> 0, false);

    let h0 = 0x6a09e667;
    let h1 = 0xbb67ae85;
    let h2 = 0x3c6ef372;
    let h3 = 0xa54ff53a;
    let h4 = 0x510e527f;
    let h5 = 0x9b05688c;
    let h6 = 0x1f83d9ab;
    let h7 = 0x5be0cd19;

    const w = new Uint32Array(64);
    for (let offset = 0; offset < totalLen; offset += 64) {
      for (let i = 0; i < 16; i++) {
        w[i] = view.getUint32(offset + i * 4, false);
      }
      for (let i = 16; i < 64; i++) {
        const s0 =
          ((w[i - 15] >>> 7) | (w[i - 15] << 25)) ^
          ((w[i - 15] >>> 18) | (w[i - 15] << 14)) ^
          (w[i - 15] >>> 3);
        const s1 =
          ((w[i - 2] >>> 17) | (w[i - 2] << 15)) ^
          ((w[i - 2] >>> 19) | (w[i - 2] << 13)) ^
          (w[i - 2] >>> 10);
        w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
      }

      let a = h0;
      let b = h1;
      let c = h2;
      let d = h3;
      let e = h4;
      let f = h5;
      let g = h6;
      let h = h7;

      for (let i = 0; i < 64; i++) {
        const S1 = ((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7));
        const ch = (e & f) ^ (~e & g);
        const temp1 = (h + S1 + ch + SHA256_K[i] + w[i]) >>> 0;
        const S0 = ((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10));
        const maj = (a & b) ^ (a & c) ^ (b & c);
        const temp2 = (S0 + maj) >>> 0;

        h = g;
        g = f;
        f = e;
        e = (d + temp1) >>> 0;
        d = c;
        c = b;
        b = a;
        a = (temp1 + temp2) >>> 0;
      }

      h0 = (h0 + a) >>> 0;
      h1 = (h1 + b) >>> 0;
      h2 = (h2 + c) >>> 0;
      h3 = (h3 + d) >>> 0;
      h4 = (h4 + e) >>> 0;
      h5 = (h5 + f) >>> 0;
      h6 = (h6 + g) >>> 0;
      h7 = (h7 + h) >>> 0;
    }

    return [h0, h1, h2, h3, h4, h5, h6, h7]
      .map((n) => n.toString(16).padStart(8, "0"))
      .join("");
  }

  function isValidWinningLine(card, line) {
    if (!card || !Array.isArray(card.valid_lines) || !card.salt) {
      return false;
    }
    const token = `${card.salt}:${line.cells.join(",")}`;
    const digest = sha256Hex(token).slice(0, 24);
    return card.valid_lines.includes(digest);
  }

  function splitCompletedLines(card, marks) {
    const valid = [];
    const decoy = [];
    for (const line of winningLines) {
      if (line.cells.every((idx) => marks.has(idx))) {
        if (isValidWinningLine(card, line)) {
          valid.push(line);
        } else {
          decoy.push(line);
        }
      }
    }
    return { valid, decoy };
  }

  function showToast(message) {
    if (toastTimer) window.clearTimeout(toastTimer);
    toastEl.textContent = message;
    toastEl.classList.remove("hidden");
    toastTimer = window.setTimeout(() => {
      toastEl.classList.add("hidden");
      toastTimer = null;
    }, 4800);
  }

  function hideToast() {
    if (toastTimer) {
      window.clearTimeout(toastTimer);
      toastTimer = null;
    }
    toastEl.classList.add("hidden");
  }

  // ---------------------------------------------------------------------------
  // Winning Lines (7 rows, 7 columns, 2 diagonals)
  // ---------------------------------------------------------------------------

  function buildWinningLines(size) {
    const lines = [];
    for (let r = 0; r < size; r++) {
      const cells = [];
      for (let c = 0; c < size; c++) cells.push(r * size + c);
      lines.push({ key: `row-${r}`, name: `Zeile ${r + 1}`, cells });
    }
    for (let c = 0; c < size; c++) {
      const cells = [];
      for (let r = 0; r < size; r++) cells.push(r * size + c);
      lines.push({ key: `col-${c}`, name: `Spalte ${c + 1}`, cells });
    }
    const diag1 = [];
    const diag2 = [];
    for (let i = 0; i < size; i++) {
      diag1.push(i * size + i);
      diag2.push(i * size + (size - 1 - i));
    }
    lines.push({ key: "diag-main", name: "Diagonale \\", cells: diag1 });
    lines.push({ key: "diag-anti", name: "Diagonale /", cells: diag2 });
    return lines;
  }

  // ---------------------------------------------------------------------------
  // LocalStorage Persistence (fingerprinted per card content)
  // ---------------------------------------------------------------------------

  function hashStrings(arr) {
    let h = 2166136261;
    for (let i = 0; i < arr.length; i++) {
      const s = arr[i];
      for (let j = 0; j < s.length; j++) {
        h ^= s.charCodeAt(j);
        h = Math.imul(h, 16777619);
      }
      h ^= 124;
      h = Math.imul(h, 16777619);
    }
    return (h >>> 0).toString(36);
  }

  function storageKeyForCard(card) {
    const meta = appData.meta;
    const fp = hashStrings(card.cells.map((c) => c.text));
    return `neujahrsbingo:v1:${meta.old_year}-${meta.new_year}:card-${card.id}:${fp}`;
  }

  function loadMarksForCard(card) {
    try {
      const raw = localStorage.getItem(storageKeyForCard(card));
      if (!raw) return new Set();
      const parsed = JSON.parse(raw);
      if (!Array.isArray(parsed)) return new Set();
      const maxIdx = card.cells.length;
      return new Set(
        parsed.filter((n) => Number.isInteger(n) && n >= 0 && n < maxIdx)
      );
    } catch {
      return new Set();
    }
  }

  function saveMarksForCard(card, marks) {
    try {
      const key = storageKeyForCard(card);
      if (marks.size === 0) {
        localStorage.removeItem(key);
      } else {
        localStorage.setItem(key, JSON.stringify(Array.from(marks).sort((a, b) => a - b)));
      }
    } catch {
      // Ignore private-mode storage quota errors
    }
  }

  // ---------------------------------------------------------------------------
  // URL Helpers (?card=N)
  // ---------------------------------------------------------------------------

  function getCardIdFromUrl() {
    const params = new URLSearchParams(window.location.search);
    const val = parseInt(params.get("card") || "", 10);
    return Number.isInteger(val) ? val : null;
  }

  function setCardIdInUrl(cardId) {
    try {
      const url = new URL(window.location.href);
      if (cardId == null) {
        url.searchParams.delete("card");
      } else {
        url.searchParams.set("card", String(cardId));
      }
      window.history.replaceState({}, "", url.toString());
    } catch {
      // Ignore if running in restricted context
    }
  }

  // ---------------------------------------------------------------------------
  // Festive Fireworks Engine (HTML5 Canvas)
  // ---------------------------------------------------------------------------

  const fireworks = (() => {
    const canvas = document.getElementById("fireworks-canvas");
    const ctx = canvas.getContext("2d");
    const palette = [
      "#D4A017", // Festive gold
      "#FFD166", // Warm champagne gold
      "#FFF3C4", // Bright spark cream
      "#2B5EA7", // Royal navy spark
      "#60A5FA", // Sky glint
      "#F97316", // Amber ember
      "#FFFFFF", // Crisp starlight
    ];

    let rockets = [];
    let particles = [];
    let rafId = null;
    let launchTimers = [];
    let width = 0;
    let height = 0;

    function resize() {
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      width = window.innerWidth;
      height = window.innerHeight;
      canvas.width = Math.floor(width * dpr);
      canvas.height = Math.floor(height * dpr);
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    }

    function spawnRocket(targetXRatio) {
      const startX = width * (0.18 + Math.random() * 0.64);
      const targetX =
        targetXRatio != null
          ? width * targetXRatio
          : width * (0.14 + Math.random() * 0.72);
      const targetY = height * (0.16 + Math.random() * 0.34);
      const steps = 26 + Math.random() * 14;
      rockets.push({
        x: startX,
        y: height + 10,
        vx: (targetX - startX) / steps,
        vy: (targetY - (height + 10)) / steps,
        targetY,
        color: palette[Math.floor(Math.random() * 3)],
        trail: [],
      });
    }

    function explode(x, y) {
      const count = 48 + Math.floor(Math.random() * 28);
      const primary = palette[Math.floor(Math.random() * palette.length)];
      const secondary = palette[Math.floor(Math.random() * 3)];
      const isRing = Math.random() < 0.28;

      for (let i = 0; i < count; i++) {
        const angle = isRing
          ? (Math.PI * 2 * i) / count + (Math.random() - 0.5) * 0.08
          : Math.random() * Math.PI * 2;
        const speed = isRing
          ? 3.2 + Math.random() * 1.4
          : 1.2 + Math.random() * 5.2;
        particles.push({
          x,
          y,
          vx: Math.cos(angle) * speed,
          vy: Math.sin(angle) * speed,
          alpha: 1,
          decay: 0.013 + Math.random() * 0.013,
          gravity: 0.055 + Math.random() * 0.02,
          drag: 0.968,
          size: 1.8 + Math.random() * 2.2,
          color: i % 3 === 0 ? secondary : primary,
          twinkle: Math.random() < 0.45,
        });
      }
    }

    function tick() {
      ctx.clearRect(0, 0, width, height);

      // Update rockets
      for (let i = rockets.length - 1; i >= 0; i--) {
        const r = rockets[i];
        r.trail.push({ x: r.x, y: r.y });
        if (r.trail.length > 7) r.trail.shift();

        r.x += r.vx;
        r.y += r.vy;

        // Draw rocket trail
        for (let t = 0; t < r.trail.length; t++) {
          const pt = r.trail[t];
          ctx.beginPath();
          ctx.arc(pt.x, pt.y, 1.8 * ((t + 1) / r.trail.length), 0, Math.PI * 2);
          ctx.fillStyle = `rgba(255, 224, 130, ${(t + 1) / r.trail.length * 0.85})`;
          ctx.fill();
        }

        ctx.beginPath();
        ctx.arc(r.x, r.y, 2.6, 0, Math.PI * 2);
        ctx.fillStyle = "#FFF8DC";
        ctx.fill();

        if (r.y <= r.targetY) {
          explode(r.x, r.y);
          rockets.splice(i, 1);
        }
      }

      // Update burst particles
      for (let i = particles.length - 1; i >= 0; i--) {
        const p = particles[i];
        p.vx *= p.drag;
        p.vy = p.vy * p.drag + p.gravity;
        p.x += p.vx;
        p.y += p.vy;
        p.alpha -= p.decay;

        if (p.alpha <= 0) {
          particles.splice(i, 1);
          continue;
        }

        const flicker = p.twinkle ? 0.55 + Math.random() * 0.45 : 1;
        ctx.save();
        ctx.globalAlpha = Math.max(0, p.alpha * flicker);
        ctx.fillStyle = p.color;
        ctx.beginPath();
        ctx.arc(p.x, p.y, p.size, 0, Math.PI * 2);
        ctx.fill();
        ctx.restore();
      }

      if (rockets.length > 0 || particles.length > 0) {
        rafId = window.requestAnimationFrame(tick);
      } else {
        ctx.clearRect(0, 0, width, height);
        rafId = null;
      }
    }

    function launchShow() {
      const reduced = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
      resize();
      launchTimers.forEach((id) => window.clearTimeout(id));
      launchTimers = [];

      if (reduced) {
        // Gentle single golden burst for reduced-motion users
        explode(width * 0.35, height * 0.28);
        explode(width * 0.65, height * 0.28);
        if (!rafId) rafId = window.requestAnimationFrame(tick);
        return;
      }

      // Choreographed New Year's Eve salvo
      const schedule = [
        [0, 0.25],
        [120, 0.75],
        [260, 0.5],
        [620, 0.2],
        [780, 0.8],
        [1050, 0.42],
        [1280, 0.62],
        [1650, 0.3],
        [1820, 0.72],
        [2150, 0.5],
        [2420, 0.22],
        [2580, 0.78],
      ];

      schedule.forEach(([delay, xRatio]) => {
        const tid = window.setTimeout(() => {
          spawnRocket(xRatio);
          if (!rafId) rafId = window.requestAnimationFrame(tick);
        }, delay);
        launchTimers.push(tid);
      });
    }

    window.addEventListener("resize", () => {
      if (rafId) resize();
    });

    return { launchShow };
  })();

  // ---------------------------------------------------------------------------
  // Text Auto-Fitting inside 7x7 Grid Cells
  // ---------------------------------------------------------------------------

  function cellSizeClass(text) {
    const n = text.length;
    if (n > 34) return "cell-text size-xs";
    if (n > 20) return "cell-text size-sm";
    return "cell-text size-md";
  }

  function fitAllCellFonts() {
    const cells = bingoGrid.querySelectorAll(".cell");
    if (!cells.length) return;

    cells.forEach((cell) => {
      const span = cell.querySelector(".cell-text");
      if (!span) return;
      span.style.fontSize = "";

      const cs = window.getComputedStyle(cell);
      const padX = parseFloat(cs.paddingLeft) + parseFloat(cs.paddingRight);
      const padY = parseFloat(cs.paddingTop) + parseFloat(cs.paddingBottom);
      const maxW = cell.clientWidth - padX + 0.5;
      const maxH = cell.clientHeight - padY - 1;
      if (maxW <= 0 || maxH <= 0) return;

      let size = parseFloat(window.getComputedStyle(span).fontSize);
      const minSize = 6.2;

      while (
        (span.scrollWidth > maxW || span.scrollHeight > maxH) &&
        size > minSize
      ) {
        size -= 0.35;
        span.style.fontSize = `${size.toFixed(2)}px`;
      }
    });
  }

  function scheduleFontFit() {
    if (fitRaf) window.cancelAnimationFrame(fitRaf);
    fitRaf = window.requestAnimationFrame(() => {
      fitRaf = null;
      fitAllCellFonts();
    });
  }

  // ---------------------------------------------------------------------------
  // Start Screen Rendering
  // ---------------------------------------------------------------------------

  function renderStartScreen() {
    const meta = appData.meta;
    document.title = `Neujahrsbingo ${meta.old_year}/${meta.new_year}`;
    startTitle.textContent = `Frohes Neues Jahr ${meta.new_year}!`;
    startSubtitle.innerHTML =
      `<strong>Neujahrsansprache ${meta.old_year}/${meta.new_year}</strong><br>` +
      `${escapeHtml(meta.chancellor)}.`;

    if (meta.video_url) {
      videoCardLink.href = meta.video_url;
      videoCardTitle.textContent = `Neujahrsansprache ${meta.old_year}/${meta.new_year} ansehen`;
      videoSection.classList.remove("hidden");
    } else {
      videoSection.classList.add("hidden");
    }
    startCredits.textContent = meta.guest_credits || "";
    startCredits.classList.toggle("hidden", !meta.guest_credits);

    cardPickerGrid.innerHTML = "";

    appData.cards.forEach((card) => {
      const savedMarks = loadMarksForCard(card);
      const { valid: wonLines } = splitCompletedLines(card, savedMarks);

      const tile = document.createElement("button");
      tile.type = "button";
      tile.className = "picker-tile";
      if (wonLines.length > 0) {
        tile.classList.add("has-bingo");
      } else if (savedMarks.size > 0) {
        tile.classList.add("has-progress");
      }

      const badgeText =
        wonLines.length > 0
          ? `★ BINGO! (${savedMarks.size}/49)`
          : savedMarks.size > 0
            ? `${savedMarks.size} / 49 markiert`
            : "Auswählen";

      tile.innerHTML =
        `<span class="picker-label">Karte</span>` +
        `<span class="picker-num">#${card.id}</span>` +
        `<span class="picker-badge">${badgeText}</span>`;

      tile.addEventListener("click", () => openCard(card.id));
      cardPickerGrid.appendChild(tile);
    });
  }

  function showStartView() {
    activeCard = null;
    closeAllModals();
    hideToast();
    setCardIdInUrl(null);
    renderStartScreen();
    statusView.classList.add("hidden");
    gameView.classList.add("hidden");
    startView.classList.remove("hidden");
  }

  // ---------------------------------------------------------------------------
  // Board Rendering & Interaction (Tap + Long-Press Peek Zoom)
  // ---------------------------------------------------------------------------

  function openCard(cardId) {
    const card = appData.cards.find((c) => c.id === cardId);
    if (!card) {
      showStartView();
      return;
    }

    activeCard = card;
    markedSet = loadMarksForCard(card);
    const initial = splitCompletedLines(card, markedSet);
    completedValidLineKeys = new Set(initial.valid.map((l) => l.key));
    completedDecoyLineKeys = new Set(initial.decoy.map((l) => l.key));
    hideToast();
    setCardIdInUrl(card.id);

    const meta = appData.meta;
    boardTitle.textContent = `Frohes Neues Jahr ${meta.new_year}!`;
    boardSubtitle.textContent = `Neujahrsansprache ${meta.old_year}/${meta.new_year} · ${meta.chancellor}`;
    boardCredits.textContent = meta.guest_credits || "";
    boardCredits.classList.toggle("hidden", !meta.guest_credits);
    boardMeta.textContent = `Karte #${card.id} · Neujahrsbingo ${meta.old_year}/${meta.new_year}`;
    pillCardId.textContent = `Karte #${card.id}`;

    renderGrid(card);
    syncBoardState({ celebrateNew: false });

    statusView.classList.add("hidden");
    startView.classList.add("hidden");
    gameView.classList.remove("hidden");
    window.scrollTo({ top: 0, behavior: "instant" });
    scheduleFontFit();
  }

  function renderGrid(card) {
    bingoGrid.innerHTML = "";
    const centerIdx = appData.center_cell;

    card.cells.forEach((cellData, idx) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = idx === centerIdx ? "cell center-cell" : "cell";
      btn.dataset.index = String(idx);
      btn.setAttribute("role", "gridcell");
      btn.setAttribute("aria-label", cellData.text);

      const star = idx === centerIdx ? CENTER_STAR_SVG : "";
      const spanClass = cellSizeClass(cellData.text);
      btn.innerHTML =
        `${star}<span class="${spanClass}">${escapeHtml(cellData.hyph)}</span>`;

      attachCellInteraction(btn, idx);
      bingoGrid.appendChild(btn);
    });
  }

  function attachCellInteraction(btn, idx) {
    let pressTimer = null;
    let feedbackTimer = null;
    let startX = 0;
    let startY = 0;
    let moved = false;
    let longPressTriggered = false;
    let suppressNextClick = false;

    function clearTimers() {
      if (pressTimer) {
        window.clearTimeout(pressTimer);
        pressTimer = null;
      }
      if (feedbackTimer) {
        window.clearTimeout(feedbackTimer);
        feedbackTimer = null;
      }
      btn.classList.remove("pressing");
    }

    btn.addEventListener("pointerdown", (e) => {
      if (e.button !== 0 && e.pointerType === "mouse") return;
      clearTimers();
      startX = e.clientX;
      startY = e.clientY;
      moved = false;
      longPressTriggered = false;

      feedbackTimer = window.setTimeout(() => {
        btn.classList.add("pressing");
      }, 95);

      pressTimer = window.setTimeout(() => {
        longPressTriggered = true;
        suppressNextClick = true;
        clearTimers();
        openPeekModal(idx);
      }, LONG_PRESS_MS);
    });

    btn.addEventListener("pointermove", (e) => {
      if (!pressTimer) return;
      const dx = e.clientX - startX;
      const dy = e.clientY - startY;
      if (dx * dx + dy * dy > MOVE_CANCEL_PX * MOVE_CANCEL_PX) {
        moved = true;
        clearTimers();
      }
    });

    btn.addEventListener("pointerup", () => {
      clearTimers();
      if (longPressTriggered) {
        longPressTriggered = false;
      }
    });

    btn.addEventListener("pointercancel", () => {
      clearTimers();
      longPressTriggered = false;
    });

    btn.addEventListener("pointerleave", () => {
      if (pressTimer) clearTimers();
    });

    btn.addEventListener("click", (e) => {
      if (suppressNextClick) {
        suppressNextClick = false;
        e.preventDefault();
        return;
      }
      if (moved) {
        moved = false;
        return;
      }
      toggleCell(idx);
    });

    // Right-click on desktop opens peek zoom; prevents mobile long-press context menu
    btn.addEventListener("contextmenu", (e) => {
      e.preventDefault();
      clearTimers();
      openPeekModal(idx);
    });
  }

  function toggleCell(idx) {
    if (!activeCard) return;
    if (markedSet.has(idx)) {
      markedSet.delete(idx);
    } else {
      markedSet.add(idx);
    }
    saveMarksForCard(activeCard, markedSet);
    syncBoardState({ celebrateNew: true });
  }

  function syncBoardState({ celebrateNew }) {
    if (!activeCard) return;

    const { valid: validCompleted, decoy: decoyCompleted } = splitCompletedLines(
      activeCard,
      markedSet
    );
    const winningCellSet = new Set();
    validCompleted.forEach((line) => line.cells.forEach((c) => winningCellSet.add(c)));

    const cellButtons = bingoGrid.querySelectorAll(".cell");
    cellButtons.forEach((btn, idx) => {
      const isMarked = markedSet.has(idx);
      const isWin = winningCellSet.has(idx);
      btn.classList.toggle("marked", isMarked);
      btn.classList.toggle("winning", isWin);
      btn.setAttribute("aria-pressed", isMarked ? "true" : "false");
    });

    pillProgress.textContent = `${markedSet.size} / ${activeCard.cells.length}`;
    pillBingo.classList.toggle("hidden", validCompleted.length === 0);

    const newValidLines = validCompleted.filter(
      (l) => !completedValidLineKeys.has(l.key)
    );
    const newDecoyLines = decoyCompleted.filter(
      (l) => !completedDecoyLineKeys.has(l.key)
    );

    completedValidLineKeys = new Set(validCompleted.map((l) => l.key));
    completedDecoyLineKeys = new Set(decoyCompleted.map((l) => l.key));

    if (celebrateNew && newValidLines.length > 0) {
      hideToast();
      openBingoModal(validCompleted, newValidLines);
      fireworks.launchShow();
    } else if (celebrateNew && newDecoyLines.length > 0) {
      const names = newDecoyLines.map((l) => `„${l.name}“`).join(" & ");
      showToast(
        `Kein echtes Bingo – in ${names} steckt mindestens ein Gastzitat!`
      );
    }
  }

  // ---------------------------------------------------------------------------
  // Modals: Peek Zoom, Bingo Celebration, Reset Confirmation
  // ---------------------------------------------------------------------------

  function openPeekModal(idx) {
    if (!activeCard) return;
    peekCellIndex = idx;
    const size = appData.grid_size;
    const row = Math.floor(idx / size) + 1;
    const col = (idx % size) + 1;
    const isCenter = idx === appData.center_cell;
    const isMarked = markedSet.has(idx);

    peekCoord.textContent = isCenter
      ? `Zeile ${row} · Spalte ${col} · Zentrum`
      : `Zeile ${row} · Spalte ${col}`;
    peekStatus.textContent = isMarked ? "Markiert" : "Offen";
    peekStatus.classList.toggle("is-marked", isMarked);
    peekQuote.textContent = activeCard.cells[idx].text;
    peekToggle.textContent = isMarked ? "Markierung entfernen" : "Markieren";

    peekModal.classList.remove("hidden");
    peekToggle.focus();
  }

  function closePeekModal() {
    peekModal.classList.add("hidden");
    peekCellIndex = null;
  }

  function openBingoModal(allCompletedLines, newlyCompletedLines) {
    if (!activeCard) return;
    const count = allCompletedLines.length;
    bingoHeading.textContent = count > 1 ? `${count}× BINGO!` : "BINGO!";

    const focusLines =
      newlyCompletedLines && newlyCompletedLines.length > 0
        ? newlyCompletedLines
        : allCompletedLines;
    const names = focusLines.map((l) => l.name).join(" & ");
    bingoSubheading.textContent = `Karte #${activeCard.id} · ${names} vollständig!`;

    bingoLinesContainer.innerHTML = "";
    allCompletedLines.forEach((line) => {
      const box = document.createElement("div");
      box.className = "bingo-line-box";

      const title = document.createElement("div");
      title.className = "bingo-line-title";
      title.textContent = line.name;

      const list = document.createElement("ol");
      list.className = "bingo-quote-list";
      line.cells.forEach((cellIdx) => {
        const li = document.createElement("li");
        li.textContent = activeCard.cells[cellIdx].text;
        list.appendChild(li);
      });

      box.appendChild(title);
      box.appendChild(list);
      bingoLinesContainer.appendChild(box);
    });

    bingoModal.classList.remove("hidden");
    bingoContinue.focus();
  }

  function closeBingoModal() {
    bingoModal.classList.add("hidden");
  }

  function openResetModal() {
    if (!activeCard || markedSet.size === 0) return;
    resetModal.classList.remove("hidden");
    resetCancel.focus();
  }

  function closeResetModal() {
    resetModal.classList.add("hidden");
  }

  function closeAllModals() {
    closePeekModal();
    closeBingoModal();
    closeResetModal();
  }

  // ---------------------------------------------------------------------------
  // Utilities & Event Wiring
  // ---------------------------------------------------------------------------

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  btnBack.addEventListener("click", showStartView);
  btnReset.addEventListener("click", openResetModal);

  pillBingo.addEventListener("click", () => {
    const { valid: completed } = splitCompletedLines(activeCard, markedSet);
    if (completed.length > 0) {
      openBingoModal(completed, completed);
      fireworks.launchShow();
    }
  });

  toastEl.addEventListener("click", hideToast);

  peekToggle.addEventListener("click", () => {
    if (peekCellIndex != null) {
      const idx = peekCellIndex;
      closePeekModal();
      toggleCell(idx);
    }
  });
  peekClose.addEventListener("click", closePeekModal);
  peekModal.addEventListener("click", (e) => {
    if (e.target === peekModal) closePeekModal();
  });

  bingoFireworksAgain.addEventListener("click", () => fireworks.launchShow());
  bingoContinue.addEventListener("click", closeBingoModal);
  bingoModal.addEventListener("click", (e) => {
    if (e.target === bingoModal) closeBingoModal();
  });

  resetConfirm.addEventListener("click", () => {
    if (!activeCard) return;
    markedSet.clear();
    completedValidLineKeys.clear();
    completedDecoyLineKeys.clear();
    hideToast();
    saveMarksForCard(activeCard, markedSet);
    syncBoardState({ celebrateNew: false });
    closeResetModal();
  });
  resetCancel.addEventListener("click", closeResetModal);
  resetModal.addEventListener("click", (e) => {
    if (e.target === resetModal) closeResetModal();
  });

  document.addEventListener("keydown", (e) => {
    if (e.key === "Escape") closeAllModals();
  });

  window.addEventListener("resize", () => {
    if (activeCard) scheduleFontFit();
  });

  window.addEventListener("orientationchange", () => {
    if (activeCard) window.setTimeout(scheduleFontFit, 120);
  });

  // ---------------------------------------------------------------------------
  // Bootstrap
  // ---------------------------------------------------------------------------

  async function init() {
    try {
      const res = await fetch("cards.json", { cache: "no-store" });
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      appData = await res.json();
      winningLines = buildWinningLines(appData.grid_size || 7);

      const urlCardId = getCardIdFromUrl();
      if (urlCardId != null && appData.cards.some((c) => c.id === urlCardId)) {
        openCard(urlCardId);
      } else {
        showStartView();
      }
    } catch (err) {
      statusSpinner.classList.add("hidden");
      const isFileProto = window.location.protocol === "file:";
      statusMessage.innerHTML = isFileProto
        ? "Die Bingokarten können im Browser nicht direkt über <code>file://</code> geladen werden.<br>" +
          "Starte lokal z.&nbsp;B. <code>python -m http.server -d docs 8000</code> oder öffne die Seite über GitHub Pages."
        : `Fehler beim Laden von <code>cards.json</code> (${escapeHtml(err.message)}).`;
    }
  }

  init();
})();
