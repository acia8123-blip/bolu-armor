// variant-agy.js — Original Season 3 ("Combined Arms", s3.0.1) Armor controller
// Iteration 2:
//  - Zero-alloc inline binary heap Dijkstra in hello() (fast in QuickJS)
//  - Strict tile-center 4-connected flow following (eliminates building/corner wedging)
//  - Proper timer-based unstick recovery (no per-tick sign flipping)
//  - Objective-first push on heavy centre (w=3/4) while preserving halt-to-shoot accuracy
//  - All required mechanics: precomputed Dijkstra/BFS, contact memory, focus fire,
//    lead targeting, preferred range, retreat/kite when outgunned, split objectives,
//    artillery dodge, friendly-fire lane avoidance.

const FP = 65536;
const FULL = 4096;
const HALF = 2048;
const TWO_PI = Math.PI * 2;
const ANG_TO_RAD = TWO_PI / FULL;
const RAD_TO_ANG = FULL / TWO_PI;

const INF = 1e9;
const DX4 = [1, -1, 0, 0];
const DY4 = [0, 0, 1, -1];
const DX8 = [1, -1, 0, 0, 1, 1, -1, -1];
const DY8 = [0, 0, 1, -1, 1, -1, 1, -1];

// ---------- Module State ----------
let rules = null;
let map = null;
let side = 0;
let W = 128;
let H = 128;
let N = 16384;

let terrainArr = null;
let heightArr = null;
let groundArr = null;
let forestLimit = 4;
let passable = null; // Uint8Array(N)
let tileCost = null; // Float32Array(N)

let spawnPt = [0, 0];
let enemySpawnPt = [0, 0];
let mapCentre = [0, 0];

let spawnField = null; // Float32Array(N)
let objFields = []; // Float32Array(N) per objective
let objMeta = []; // metadata per objective

// Reusable heap buffers for Dijkstra (allocated once in hello)
let _heapIdx = null;
let _heapDist = null;
let _visited = null;

// Contact memory & unit tracking
let memById = new Map();
let memList = []; // flat array of active entries for fast zero-alloc iteration
let unitState = new Map();
let unitTargets = new Map();

let lastMineTick = -999;
let lastSmokeTick = -999;
let smokesList = [];
let smokeCount = 0;

// Reusable tiny buffers
const _escapeVec = [0, 0];
const _leadOut = [0, 0];
const _moveOut = { steer: 0, throttle: 0 };
const _objCount = new Int8Array(8);
const _objVal = new Float32Array(8);

// ---------- Fast Math Helpers ----------
function normAng(a) {
  return (a | 0) & (FULL - 1);
}
function angDiff(from, to) {
  let d = (to - from) & (FULL - 1);
  if (d >= HALF) d -= FULL;
  return d;
}
function clampInt(v, lo, hi) {
  const n = Math.round(v);
  return n < lo ? lo : n > hi ? hi : n;
}
function dist(ax, ay, bx, by) {
  return Math.hypot(bx - ax, by - ay);
}
function angleTo(ax, ay, bx, by) {
  return normAng(Math.round(Math.atan2(by - ay, bx - ax) * RAD_TO_ANG));
}
function isPassableTile(tx, ty) {
  if (tx < 0 || ty < 0 || tx >= W || ty >= H) return false;
  return passable[ty * W + tx] === 1;
}
function isPassablePos(x, y) {
  const tx = x >> 16;
  const ty = y >> 16;
  if (tx < 0 || ty < 0 || tx >= W || ty >= H) return false;
  return passable[ty * W + tx] === 1;
}
function getGround(idx) {
  return groundArr ? groundArr[idx] : heightArr[idx];
}

// ---------- Zero-Alloc Dijkstra (4-connected, corner-safe) ----------
function computeDijkstra(seedTiles) {
  const d = new Float32Array(N);
  d.fill(INF);
  _visited.fill(0);

  const hIdx = _heapIdx;
  const hDst = _heapDist;
  let hSize = 0;

  for (let s = 0; s < seedTiles.length; s++) {
    const idx = seedTiles[s];
    if (idx >= 0 && idx < N && passable[idx] === 1 && d[idx] > 0) {
      d[idx] = 0;
      let i = hSize++;
      hIdx[i] = idx;
      hDst[i] = 0;
      while (i > 0) {
        const p = (i - 1) >> 1;
        if (hDst[p] <= hDst[i]) break;
        const ti = hIdx[p], td = hDst[p];
        hIdx[p] = hIdx[i]; hDst[p] = hDst[i];
        hIdx[i] = ti; hDst[i] = td;
        i = p;
      }
    }
  }

  // Fallback if seed tile itself is blocked
  if (hSize === 0 && seedTiles.length > 0) {
    const base = seedTiles[0];
    const bx = base % W, by = (base / W) | 0;
    for (let r = 1; r < 12 && hSize === 0; r++) {
      for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
          if (Math.abs(dx) !== r && Math.abs(dy) !== r) continue;
          const nx = bx + dx, ny = by + dy;
          if (isPassableTile(nx, ny)) {
            const ni = ny * W + nx;
            d[ni] = 0;
            hIdx[hSize] = ni;
            hDst[hSize] = 0;
            hSize++;
          }
        }
      }
    }
  }

  while (hSize > 0) {
    const cur = hIdx[0];
    const cd = hDst[0];
    const last = --hSize;
    if (last > 0) {
      hIdx[0] = hIdx[last];
      hDst[0] = hDst[last];
      let i = 0;
      while (true) {
        const l = (i << 1) + 1;
        const r = l + 1;
        let sm = i;
        if (l < hSize && hDst[l] < hDst[sm]) sm = l;
        if (r < hSize && hDst[r] < hDst[sm]) sm = r;
        if (sm === i) break;
        const ti = hIdx[sm], td = hDst[sm];
        hIdx[sm] = hIdx[i]; hDst[sm] = hDst[i];
        hIdx[i] = ti; hDst[i] = td;
        i = sm;
      }
    }

    if (_visited[cur]) continue;
    _visited[cur] = 1;

    const cx = cur % W;
    const cy = (cur / W) | 0;

    for (let k = 0; k < 4; k++) {
      const nx = cx + DX4[k];
      const ny = cy + DY4[k];
      if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      const ni = ny * W + nx;
      if (passable[ni] === 0 || _visited[ni]) continue;
      const nd = cd + tileCost[ni];
      if (nd < d[ni]) {
        d[ni] = nd;
        if (hSize < hIdx.length) {
          let i = hSize++;
          hIdx[i] = ni;
          hDst[i] = nd;
          while (i > 0) {
            const p = (i - 1) >> 1;
            if (hDst[p] <= hDst[i]) break;
            const ti = hIdx[p], td = hDst[p];
            hIdx[p] = hIdx[i]; hDst[p] = hDst[i];
            hIdx[i] = ti; hDst[i] = td;
            i = p;
          }
        }
      }
    }
  }
  return d;
}

function objectiveSeedTiles(obj) {
  const cx = obj.x >> 16;
  const cy = obj.y >> 16;
  const out = [];
  const radTiles = Math.max(0, Math.min(2, Math.floor((obj.radius || FP) / FP) - 2));
  for (let dy = -radTiles; dy <= radTiles; dy++) {
    for (let dx = -radTiles; dx <= radTiles; dx++) {
      if (dx * dx + dy * dy <= radTiles * radTiles + 1) {
        const tx = cx + dx, ty = cy + dy;
        if (isPassableTile(tx, ty)) out.push(ty * W + tx);
      }
    }
  }
  if (out.length === 0) {
    out.push(Math.max(0, Math.min(H - 1, cy)) * W + Math.max(0, Math.min(W - 1, cx)));
  }
  return out;
}

// ---------- Strict Tile-Center Flow Following ----------
function sampleField(field, x, y) {
  const tx = x >> 16;
  const ty = y >> 16;
  if (tx < 0 || ty < 0 || tx >= W || ty >= H) return INF;
  return field[ty * W + tx];
}

function followFlowPoint(field, x, y, directGoalX, directGoalY) {
  const tx = x >> 16;
  const ty = y >> 16;
  if (tx < 0 || ty < 0 || tx >= W || ty >= H) {
    return angleTo(x, y, directGoalX, directGoalY);
  }
  const curIdx = ty * W + tx;
  const curD = field[curIdx];
  if (curD >= INF * 0.5) {
    return angleTo(x, y, directGoalX, directGoalY);
  }

  // Close to goal with clear tile path
  const gd = dist(x, y, directGoalX, directGoalY);
  if (gd < FP * 1.8 && isPassablePos((x + directGoalX) >> 1, (y + directGoalY) >> 1)) {
    return angleTo(x, y, directGoalX, directGoalY);
  }

  // Step 1: pick best strictly-safe neighbor (diagonal ONLY if both flanking orth tiles are open!)
  let bestX = tx, bestY = ty, bestD = curD;
  let bestDiag = false;
  for (let k = 0; k < 8; k++) {
    const dx = DX8[k], dy = DY8[k];
    const nx = tx + dx, ny = ty + dy;
    if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
    if (passable[ny * W + nx] === 0) continue;
    const isDiag = dx !== 0 && dy !== 0;
    if (isDiag) {
      // Never cut corners around buildings/ruins/water! Also require extra clearance from tight 1-tile slots
      if (passable[ty * W + (tx + dx)] === 0 || passable[(ty + dy) * W + tx] === 0) continue;
    }
    const nd = field[ny * W + nx];
    // Bias slightly toward cardinal tile-center movement near walls so hulls stay centered
    const penalty = isDiag ? 0.14 : 0;
    if (nd + penalty < bestD) {
      bestD = nd + penalty;
      bestX = nx;
      bestY = ny;
      bestDiag = isDiag;
    }
  }

  if (bestX === tx && bestY === ty) {
    return angleTo(x, y, directGoalX, directGoalY);
  }

  // Aim strictly at the center of the next safe tile (plus 1 cardinal tile ahead ONLY if completely open)
  let aimTx = bestX, aimTy = bestY;
  if (!bestDiag) {
    const sdx = bestX - tx, sdy = bestY - ty;
    const nx2 = bestX + sdx, ny2 = bestY + sdy;
    if (isPassableTile(nx2, ny2) && field[ny2 * W + nx2] < field[bestY * W + bestX]) {
      // Only look ahead if the hull center is already well-aligned with the corridor
      const cOffX = Math.abs((x & 65535) - 32768);
      const cOffY = Math.abs((y & 65535) - 32768);
      if ((sdx !== 0 && cOffY < 14000) || (sdy !== 0 && cOffX < 14000)) {
        aimTx = nx2;
        aimTy = ny2;
      }
    }
  }

  return angleTo(x, y, aimTx * FP + 32768, aimTy * FP + 32768);
}

// ---------- Fast Tile-Exact Raycast LOS ----------
function isBlockedBySmoke(ax, ay, bx, by) {
  if (smokeCount === 0) return false;
  const dx = bx - ax, dy = by - ay;
  const lenSq = dx * dx + dy * dy;
  if (lenSq < 1) return false;
  for (let i = 0; i < smokeCount; i++) {
    const s = smokesList[i];
    const sr = s.radius;
    let t = ((s.x - ax) * dx + (s.y - ay) * dy) / lenSq;
    if (t < 0) t = 0; else if (t > 1) t = 1;
    const px = ax + dx * t - s.x;
    const py = ay + dy * t - s.y;
    if (px * px + py * py <= sr * sr) return true;
  }
  return false;
}

function hasDirectLOS(ax, ay, bx, by, eyeH, targetH, checkSmoke, checkForest) {
  if (checkSmoke && isBlockedBySmoke(ax, ay, bx, by)) return false;

  const dx = bx - ax, dy = by - ay;
  const totalDist = Math.hypot(dx, dy);
  if (totalDist < FP * 0.5) return true;

  const stepFP = FP * 0.55;
  const steps = Math.min(72, Math.ceil(totalDist / stepFP));
  const inv = 1 / steps;

  const sTx = Math.max(0, Math.min(W - 1, ax >> 16));
  const sTy = Math.max(0, Math.min(H - 1, ay >> 16));
  const eTx = Math.max(0, Math.min(W - 1, bx >> 16));
  const eTy = Math.max(0, Math.min(H - 1, by >> 16));
  const z0 = getGround(sTy * W + sTx) + eyeH;
  const z1 = getGround(eTy * W + eTx) + targetH;

  let prevTx = sTx, prevTy = sTy;
  let forestTiles = 0;

  for (let s = 1; s < steps; s++) {
    const t = s * inv;
    const tx = (ax + dx * t) >> 16;
    const ty = (ay + dy * t) >> 16;
    if (tx < 0 || ty < 0 || tx >= W || ty >= H) return false;
    if (tx === prevTx && ty === prevTy) continue;

    if (tx !== prevTx && ty !== prevTy) {
      const zRay = z0 + (z1 - z0) * t;
      const i1 = prevTy * W + tx;
      const i2 = ty * W + prevTx;
      const b1 = terrainArr[i1] === 6 || (terrainArr[i1] === 8 && heightArr[i1] > zRay);
      const b2 = terrainArr[i2] === 6 || (terrainArr[i2] === 8 && heightArr[i2] > zRay);
      if (b1 && b2) return false;
    }

    const idx = ty * W + tx;
    const tc = terrainArr[idx];
    if (tc === 6) return false;
    const zRay = z0 + (z1 - z0) * t;
    if (heightArr[idx] > zRay) return false;

    if (checkForest && tc === 1) {
      forestTiles++;
      if (forestTiles >= forestLimit) return false;
    }

    prevTx = tx;
    prevTy = ty;
  }
  return true;
}

// ---------- Friendly-Fire Lane Check ----------
function findFriendlyBlocker(shooter, tx, ty, aliveUnits) {
  const dx = tx - shooter.x;
  const dy = ty - shooter.y;
  const lenSq = dx * dx + dy * dy;
  if (lenSq < 1) return null;

  for (let i = 0; i < aliveUnits.length; i++) {
    const f = aliveUnits[i];
    if (f.id === shooter.id || f.kind === "drone") continue;
    const t = ((f.x - shooter.x) * dx + (f.y - shooter.y) * dy) / lenSq;
    if (t <= 0.02 || t >= 0.98) continue;
    const cx = shooter.x + dx * t - f.x;
    const cy = shooter.y + dy * t - f.y;
    const fRad = rules.units[f.kind].radius + 14000;
    if (cx * cx + cy * cy < fRad * fRad) return f;
  }
  return null;
}

// ---------- Lead Target Computation ----------
function computeLeadPoint(shooter, targetMem, gun, isArty) {
  let px = targetMem.x;
  let py = targetMem.y;
  const vx = targetMem.vx;
  const vy = targetMem.vy;
  if (vx * vx + vy * vy < 10000) {
    _leadOut[0] = px | 0;
    _leadOut[1] = py | 0;
    return _leadOut;
  }

  if (isArty) {
    const d0 = dist(shooter.x, shooter.y, px, py);
    const tof = Math.min(85, (40 + d0 / FP) * 0.85);
    px = targetMem.x + vx * tof;
    py = targetMem.y + vy * tof;
  } else {
    const ss = gun.shellSpeed || 196608;
    for (let it = 0; it < 3; it++) {
      const d = dist(shooter.x, shooter.y, px, py);
      const t = Math.min(18, d / ss);
      px = targetMem.x + vx * t;
      py = targetMem.y + vy * t;
    }
  }

  _leadOut[0] = clampInt(px, FP, (W - 1) * FP);
  _leadOut[1] = clampInt(py, FP, (H - 1) * FP);
  return _leadOut;
}

// ---------- Contact Memory Update (Zero Set Alloc) ----------
function updateMemory(o, aliveUnits) {
  const tick = o.tick;
  for (let i = 0; i < memList.length; i++) {
    memList[i].seenNow = false;
  }

  const contacts = o.contacts;
  for (let i = 0; i < contacts.length; i++) {
    const c = contacts[i];
    const prev = memById.get(c.id);
    const rad = c.heading * ANG_TO_RAD;
    const hvx = Math.cos(rad) * c.speed;
    const hvy = Math.sin(rad) * c.speed;

    let vx = hvx, vy = hvy;
    if (prev && tick > prev.lastSeenTick && tick - prev.lastSeenTick <= 15) {
      const dt = tick - prev.lastSeenTick;
      const ovx = (c.x - prev.x) / dt;
      const ovy = (c.y - prev.y) / dt;
      if (Math.hypot(ovx, ovy) < FP * 0.6) {
        vx = ovx * 0.65 + hvx * 0.35;
        vy = ovy * 0.65 + hvy * 0.35;
      }
    }

    if (prev) {
      prev.kind = c.kind;
      prev.x = c.x;
      prev.y = c.y;
      prev.vx = vx;
      prev.vy = vy;
      prev.heading = c.heading;
      prev.speed = c.speed;
      prev.hpFrac = c.hpFrac;
      prev.lastSeenTick = tick;
      prev.seenNow = true;
    } else {
      const entry = {
        id: c.id, kind: c.kind, x: c.x, y: c.y,
        vx, vy, heading: c.heading, speed: c.speed,
        hpFrac: c.hpFrac, lastSeenTick: tick, seenNow: true,
      };
      memById.set(c.id, entry);
      memList.push(entry);
    }
  }

  // In-place compaction / expiry
  let write = 0;
  for (let i = 0; i < memList.length; i++) {
    const m = memList[i];
    if (m.seenNow) {
      memList[write++] = m;
      continue;
    }
    const age = tick - m.lastSeenTick;
    if (age > 400) {
      memById.delete(m.id);
      continue;
    }
    if (age <= 25 && (Math.abs(m.vx) > 50 || Math.abs(m.vy) > 50)) {
      const nx = clampInt(m.x + m.vx, FP, (W - 1) * FP);
      const ny = clampInt(m.y + m.vy, FP, (H - 1) * FP);
      if (m.kind === "drone" || isPassablePos(nx, ny)) {
        m.x = nx;
        m.y = ny;
      } else {
        m.vx = 0;
        m.vy = 0;
      }
    }
    let cleared = false;
    if (age > 6) {
      for (let j = 0; j < aliveUnits.length; j++) {
        const u = aliveUnits[j];
        const sr = rules.units[u.kind].sensorRange * 0.55;
        if (dist(u.x, u.y, m.x, m.y) < sr) {
          if (hasDirectLOS(u.x, u.y, m.x, m.y, rules.units[u.kind].eyeHeight, 3, true, false)) {
            memById.delete(m.id);
            cleared = true;
            break;
          }
        }
      }
    }
    if (!cleared) memList[write++] = m;
  }
  memList.length = write;
}

// ---------- Value / Power Helpers ----------
function enemyValueWeight(kind) {
  if (kind === "mbt") return 1.6;
  if (kind === "missile") return 1.5;
  if (kind === "artillery") return 1.35;
  if (kind === "apc") return 1.25;
  if (kind === "scout") return 0.95;
  if (kind === "engineer") return 0.95;
  return 0.85;
}

function unitPower(kind, hpNorm) {
  let base = 1.0;
  if (kind === "mbt") base = 3.2;
  else if (kind === "missile") base = 2.0;
  else if (kind === "artillery") base = 1.5;
  else if (kind === "apc") base = 1.35;
  else if (kind === "scout") base = 0.85;
  else if (kind === "engineer") base = 0.5;
  else if (kind === "drone") base = 0.1;
  return base * (0.35 + 0.65 * hpNorm);
}

// ---------- Focus-Fire Target Selection ----------
function pickBestTarget(u, spec, contacts, aliveUnits) {
  const gun = spec.gun;
  const activeGun = gun.mode === "none" ? spec.secondary : gun;
  if (!activeGun) return null;

  const isMissile = u.kind === "missile";
  const isArty = gun.mode === "indirect";
  const isDirect = gun.mode === "direct" && !isMissile;
  const canHitAir = isMissile || Boolean(activeGun.antiAir);
  const maxR = activeGun.maxRange;
  const minR = activeGun.minRange || 0;
  const eyeH = spec.eyeHeight || 5;

  let best = null;
  let bestScore = -INF;

  for (let i = 0; i < contacts.length; i++) {
    const c = contacts[i];
    if (c.kind === "drone" && !canHitAir) continue;
    const d = dist(u.x, u.y, c.x, c.y);
    if (d > maxR * 1.35) continue;

    let focusCount = 0;
    for (let j = 0; j < aliveUnits.length; j++) {
      const other = aliveUnits[j];
      if (other.id !== u.id && unitTargets.get(other.id) === c.id) focusCount++;
    }

    const hpNorm = Math.max(0.05, c.hpFrac / FP);
    const inRange = d >= minR && d <= maxR;
    const losOk = isArty || isMissile || !inRange
      ? true
      : hasDirectLOS(u.x, u.y, c.x, c.y, eyeH, c.kind === "drone" ? 38 : 3, false, true);

    let score = 0;
    if (inRange && losOk) score += 130;
    else if (inRange) score += 25;

    score += (1.1 - hpNorm) * 60;
    score -= (d / FP) * 1.65;
    score += enemyValueWeight(c.kind) * 20;
    score += focusCount * 24;

    if (isMissile && u.lockTarget === c.id) {
      score += 80 + (u.lockTicks || 0) * 3;
    }
    if (c.kind === "drone" && u.kind === "missile") score -= 45;
    if (isDirect && inRange && losOk && findFriendlyBlocker(u, c.x, c.y, aliveUnits)) {
      score -= 35;
    }

    if (score > bestScore) {
      bestScore = score;
      best = c;
    }
  }
  return best;
}

// ---------- Artillery Dodge ----------
function computeIncomingEscape(u, incoming, artySplash) {
  const safeR = artySplash + rules.units[u.kind].radius + FP * 1.7;
  let ex = 0, ey = 0, urgent = false;
  for (let i = 0; i < incoming.length; i++) {
    const inc = incoming[i];
    const d = dist(u.x, u.y, inc.x, inc.y);
    if (d < safeR) {
      urgent = true;
      const w = ((safeR - d) / safeR) * (1.2 + 25 / Math.max(1, inc.ticks));
      if (d > 256) {
        ex += ((u.x - inc.x) / d) * w;
        ey += ((u.y - inc.y) / d) * w;
      } else {
        const perp = (u.heading + 1024) * ANG_TO_RAD;
        ex += Math.cos(perp) * w;
        ey += Math.sin(perp) * w;
      }
    }
  }
  if (!urgent) return null;
  _escapeVec[0] = ex;
  _escapeVec[1] = ey;
  return _escapeVec;
}

// ---------- Steering ----------
function steerToAngle(u, spec, wantAng, throttleFrac, allowReverse, checkLocalObs) {
  let finalAng = wantAng;
  if (checkLocalObs && u.kind !== "drone") {
    const probeDist = FP * 1.15;
    const offsets = [0, 384, -384, 768, -768, 1024, -1024];
    let found = false;
    for (let i = 0; i < offsets.length; i++) {
      const a = normAng(wantAng + offsets[i]);
      const rad = a * ANG_TO_RAD;
      if (isPassablePos(u.x + Math.cos(rad) * probeDist, u.y + Math.sin(rad) * probeDist)) {
        finalAng = a;
        found = true;
        break;
      }
    }
    if (!found) {
      _moveOut.steer = FP;
      _moveOut.throttle = -FP;
      return _moveOut;
    }
  }

  const d = angDiff(u.heading, finalAng);
  if (allowReverse && Math.abs(d) > 1536) {
    const rd = angDiff(normAng(u.heading + HALF), finalAng);
    _moveOut.steer = clampInt((rd / Math.max(1, spec.turnRate)) * FP, -FP, FP);
    _moveOut.throttle = -clampInt(Math.abs(throttleFrac) * FP, 0, FP);
    return _moveOut;
  }

  _moveOut.steer = clampInt((d / Math.max(1, spec.turnRate)) * FP, -FP, FP);
  const absD = Math.abs(d);
  // Pivot cleanly in place for sharp turns so hull stays centered in city/bridge lanes!
  let scale = 1.0;
  if (absD > 900) scale = 0.0;
  else if (absD > 550) scale = 0.25;
  else if (absD > 280) scale = 0.68;
  _moveOut.throttle = clampInt(throttleFrac * scale * FP, -FP, FP);
  return _moveOut;
}

// ---------- Split Objective Assignment ----------
function assignObjectives(o, aliveUnits, assignments) {
  assignments.clear();
  const objs = o.objectives || [];
  const numObjs = Math.min(8, objs.length);
  if (numObjs === 0) return;

  const centreOpensAt = (rules.objectives && rules.objectives.centreOpensAt) || 0;
  let centreIdx = -1;
  let maxW = 0;

  for (let k = 0; k < numObjs; k++) {
    _objCount[k] = 0;
    const ob = objs[k];
    const meta = objMeta[k];
    if (ob.weight > maxW || (meta && meta.isCentre)) {
      if (meta && meta.isCentre) centreIdx = k;
      maxW = ob.weight;
    }

    let val = ob.weight * 1.65;
    if (meta && meta.isCentre && centreOpensAt > 0) {
      const untilOpen = centreOpensAt - o.tick;
      if (untilOpen > 260) {
        val *= 0.28; // early game: grab flank points first
      } else if (untilOpen > 0) {
        val *= 1.05 + ((260 - untilOpen) / 260) * 0.55; // rotate onto centre on time
      } else {
        val *= 1.55; // unlocked heavy centre is king!
      }
    }

    if (ob.owner === side && ob.state === "held") {
      val *= 0.52;
    } else if (ob.state === "contested") {
      val *= 1.32;
    } else if (ob.owner !== null && ob.owner !== side) {
      val *= 1.28;
    }
    _objVal[k] = val;
  }

  // Assign drones first (never count toward ground caps)
  for (let i = 0; i < aliveUnits.length; i++) {
    const u = aliveUnits[i];
    if (u.kind === "drone") {
      const targetK = centreIdx >= 0 ? centreIdx : 0;
      assignments.set(u.id, (targetK + i) % numObjs);
    }
  }

  // Separate ground units: heavy armor pushes the centre once near unlock; scouts split across flanks
  const ground = [];
  for (let i = 0; i < aliveUnits.length; i++) {
    if (aliveUnits[i].kind !== "drone") ground.push(aliveUnits[i]);
  }
  const centreActive = centreIdx >= 0 && (o.tick >= centreOpensAt - 260 || centreOpensAt === 0);

  // Score losing pressure: if enemy leads significantly or holds centre, concentrate ground armor onto centre!
  const myScore = o.score ? o.score[side] : 0;
  const enScore = o.score ? o.score[1 - side] : 0;
  const behind = enScore > myScore + 150;

  for (let i = 0; i < ground.length; i++) {
    const u = ground[i];
    let bestK = 0;
    let bestScore = -INF;

    for (let k = 0; k < numObjs; k++) {
      const ob = objs[k];
      const f = objFields[k];
      const dTiles = f ? Math.min(200, sampleField(f, u.x, u.y)) : dist(u.x, u.y, ob.x, ob.y) / FP;
      let sc = _objVal[k] * 22 - dTiles * 0.42;

      // Spread penalty: avoid stacking all 4 units on a low-weight flank, allow 2-3 on heavy centre!
      const isHeavyCentre = k === centreIdx && centreActive;
      if (isHeavyCentre) {
        sc += (u.kind === "mbt" || u.kind === "apc") ? 22 : 4;
        if (behind && ob.owner !== side) sc += 25;
        sc -= _objCount[k] >= 2 ? (_objCount[k] - 1) * 18 : 0;
      } else {
        if (u.kind === "scout" && !behind) sc += 15;
        if (u.kind === "apc") sc += ob.weight * 8;
        sc -= _objCount[k] * 24;
      }

      if (u.kind === "artillery") {
        sc = ob.weight * 8 - dTiles * 0.15;
      }

      if (sc > bestScore) {
        bestScore = sc;
        bestK = k;
      }
    }
    assignments.set(u.id, bestK);
    _objCount[bestK]++;
  }
}

// ---------- Local Threat Assessment ----------
function assessLocalThreat(u, aliveUnits, tick) {
  let enemyThreat = 0;
  let friendlyPower = 0;
  let nearestEnemyDist = INF;
  let nearestEnemy = null;
  const senseR = FP * 30;
  const allyR = FP * 19;

  for (let i = 0; i < memList.length; i++) {
    const m = memList[i];
    const age = tick - m.lastSeenTick;
    if (age > 95) continue;
    const d = dist(u.x, u.y, m.x, m.y);
    if (d < nearestEnemyDist) {
      nearestEnemyDist = d;
      nearestEnemy = m;
    }
    if (d < senseR) {
      const fade = age <= 15 ? 1.0 : Math.max(0.35, 1 - age / 140);
      enemyThreat += unitPower(m.kind, Math.max(0.15, m.hpFrac / FP)) * fade;
    }
  }

  for (let i = 0; i < aliveUnits.length; i++) {
    const a = aliveUnits[i];
    if (dist(u.x, u.y, a.x, a.y) < allyR) {
      friendlyPower += unitPower(a.kind, a.hp / a.maxHp);
    }
  }

  return { enemyThreat, friendlyPower, nearestEnemy, nearestEnemyDist };
}

function getPreferredRange(kind, maxRange) {
  if (kind === "mbt") return [FP * 16, Math.min(maxRange * 0.90, FP * 27)];
  if (kind === "scout") return [FP * 11, Math.min(maxRange * 0.94, FP * 17)];
  if (kind === "apc") return [FP * 8, Math.min(maxRange * 0.92, FP * 13)];
  if (kind === "missile") return [FP * 21, Math.min(maxRange * 0.93, FP * 37)];
  if (kind === "artillery") return [FP * 22, Math.min(maxRange * 0.88, FP * 52)];
  if (kind === "engineer") return [FP * 9, FP * 15];
  if (kind === "drone") return [FP * 22, FP * 31];
  return [FP * 10, maxRange * 0.85];
}

// Pick an open escape angle when stuck (never flips sign every tick!)
function pickUnstickPlan(u, goalField, prevSign) {
  const tx = u.x >> 16;
  const ty = u.y >> 16;
  const sign = -prevSign;

  // Prefer orthogonal neighbor tile that is passable AND reduces distance or moves away from heading
  let bestAng = normAng(u.heading + sign * 1024);
  let bestScore = -INF;
  const fwdRad = u.heading * ANG_TO_RAD;
  const fx = Math.cos(fwdRad), fy = Math.sin(fwdRad);

  for (let k = 0; k < 4; k++) {
    const nx = tx + DX4[k], ny = ty + DY4[k];
    if (!isPassableTile(nx, ny)) continue;
    const cx = nx * FP + 32768;
    const cy = ny * FP + 32768;
    const fd = goalField ? goalField[ny * W + nx] : 0;
    const dot = DX4[k] * fx + DY4[k] * fy;
    // Favor open lateral/backward exit away from the obstacle in front
    const sc = (1 - Math.abs(dot)) * 12 - Math.min(100, fd) * 0.35 + (dot < -0.5 ? 6 : 0);
    if (sc > bestScore) {
      bestScore = sc;
      bestAng = angleTo(u.x, u.y, cx, cy);
    }
  }
  return { ang: bestAng, sign };
}

const _objAssign = new Map();
const _chosenTargets = new Map();

// ---------- Controller Entrypoints ----------
globalThis.controller = {
  draft(h) {
    const d = h.draft;
    if (!d) return undefined;
    const roster = d.roster || [];
    const costs = d.costs || {};
    const ok = (arr) => {
      if (!arr || arr.length < (d.min || 3) || arr.length > (d.max || 5)) return false;
      let sum = 0;
      for (let i = 0; i < arr.length; i++) {
        if (!roster.includes(arr[i])) return false;
        sum += costs[arr[i]] ?? 99;
      }
      return sum <= (d.budget || 12);
    };
    const primary = ["mbt", "mbt", "scout", "scout"];
    if (ok(primary)) return primary;
    const fallback = ["mbt", "apc", "scout", "scout"];
    if (ok(fallback)) return fallback;
    return undefined;
  },

  hello(h) {
    rules = h.rules;
    map = h.map;
    side = h.side;
    W = map.width;
    H = map.height;
    N = W * H;

    terrainArr = map.terrain;
    heightArr = map.heights;
    groundArr = map.ground || null;
    forestLimit = rules.forestStopsShellsAfter || 4;

    passable = new Uint8Array(N);
    tileCost = new Float32Array(N);
    _heapIdx = new Int32Array(N * 2 + 64);
    _heapDist = new Float32Array(N * 2 + 64);
    _visited = new Uint8Array(N);

    const ts = rules.terrainSpeed;
    for (let i = 0; i < N; i++) {
      const spd = ts[terrainArr[i]] || 0;
      if (spd > 0) {
        passable[i] = 1;
        tileCost[i] = FP / spd;
      } else {
        passable[i] = 0;
        tileCost[i] = INF;
      }
    }

    // Wall-clearance buffer so tanks prefer the center of streets and bridge decks
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (passable[i] === 0) continue;
        let adj = 0;
        if (x > 0 && passable[i - 1] === 0) adj++;
        if (x + 1 < W && passable[i + 1] === 0) adj++;
        if (y > 0 && passable[i - W] === 0) adj++;
        if (y + 1 < H && passable[i + W] === 0) adj++;
        if (adj > 0) tileCost[i] += adj * 0.45;
      }
    }

    const sp0 = map.spawns[side];
    const sp1 = map.spawns[1 - side];
    spawnPt = [sp0[0] * FP + 32768, sp0[1] * FP + 32768];
    enemySpawnPt = [sp1[0] * FP + 32768, sp1[1] * FP + 32768];
    mapCentre = [(W >> 1) * FP + 32768, (H >> 1) * FP + 32768];

    spawnField = computeDijkstra([sp0[1] * W + sp0[0]]);
    objFields = [];
    objMeta = [];
    const objs = h.objectives || [];
    for (let k = 0; k < objs.length; k++) {
      const ob = objs[k];
      objFields.push(computeDijkstra(objectiveSeedTiles(ob)));
      const dCentre = dist(ob.x, ob.y, mapCentre[0], mapCentre[1]) / FP;
      objMeta.push({
        isCentre: dCentre < 8 || ob.weight >= 3,
        dCentre,
      });
    }

    memById.clear();
    memList.length = 0;
    unitState.clear();
    unitTargets.clear();
    lastMineTick = -999;
    lastSmokeTick = -999;
  },

  tick(o) {
    const tick = o.tick;
    smokesList = o.smokes || [];
    smokeCount = smokesList.length;

    const myUnits = o.units;
    const aliveUnits = [];
    for (let i = 0; i < myUnits.length; i++) {
      if (myUnits[i].alive) aliveUnits.push(myUnits[i]);
    }
    if (aliveUnits.length === 0) return { units: [] };

    updateMemory(o, aliveUnits);
    assignObjectives(o, aliveUnits, _objAssign);

    const incoming = o.incoming || [];
    const artySplash = (rules.units.artillery && rules.units.artillery.gun.splash) || FP * 3;
    const resupplyR = (rules.resupply && rules.resupply.radius) || FP * 3;
    const objs = o.objectives || [];

    _chosenTargets.clear();
    for (let i = 0; i < aliveUnits.length; i++) {
      const u = aliveUnits[i];
      const tgt = pickBestTarget(u, rules.units[u.kind], o.contacts, aliveUnits);
      if (tgt) {
        _chosenTargets.set(u.id, tgt);
        unitTargets.set(u.id, tgt.id);
      } else {
        unitTargets.delete(u.id);
      }
    }

    const orders = [];
    for (let i = 0; i < aliveUnits.length; i++) {
      const u = aliveUnits[i];
      const spec = rules.units[u.kind];
      const gun = spec.gun;
      const order = { id: u.id };

      let st = unitState.get(u.id);
      if (!st) {
        st = {
          blockedTicks: 0,
          stallTicks: 0,
          stuckSign: i % 2 === 0 ? 1 : -1,
          recoverTicks: 0,
          recoverAng: u.heading,
          lastX: u.x,
          lastY: u.y,
          resupplying: false,
        };
        unitState.set(u.id, st);
      }

      const movedDist = dist(u.x, u.y, st.lastX, st.lastY);
      st.lastX = u.x;
      st.lastY = u.y;
      if (u.blocked) st.blockedTicks++;
      else st.blockedTicks = 0;
      if (o.canMove && movedDist < 900 && Math.abs(u.speed) > 0) st.stallTicks++;
      else if (movedDist > 3000) st.stallTicks = 0;

      const isMissile = u.kind === "missile";
      const isArty = gun.mode === "indirect";
      const isDirect = gun.mode === "direct" && !isMissile;
      const isIndependent = u.kind === "mbt" || u.kind === "apc" || u.kind === "missile";
      const hasMoveDisp = Boolean(gun.moveDispersion && gun.moveDispersion > 0);
      const tgt = _chosenTargets.get(u.id) || null;
      const tgtMem = tgt ? memById.get(tgt.id) || tgt : null;
      const tgtDist = tgt ? dist(u.x, u.y, tgt.x, tgt.y) : INF;
      const threat = assessLocalThreat(u, aliveUnits, tick);
      const hpNorm = u.hp / u.maxHp;

      const objIdx = _objAssign.get(u.id);
      const assignedObj = objIdx !== undefined ? objs[objIdx] : null;
      const assignedField = objIdx !== undefined ? objFields[objIdx] : null;
      const needPushObj = assignedObj !== null && (assignedObj.owner !== side || assignedObj.state !== "held");
      const insideObj = assignedObj !== null && dist(u.x, u.y, assignedObj.x, assignedObj.y) <= assignedObj.radius * 0.85;

      // ---------- 1. Weapons ----------
      let wantHaltToShoot = false;
      let fireReadySoon = false;
      let ffBlocker = null;

      if (tgt && tgtMem) {
        if (isMissile) {
          order.target = tgt.id;
          order.aimAt = [tgtMem.x | 0, tgtMem.y | 0];
          const locked = u.lockTarget === tgt.id && u.lockTicks >= (gun.lockTicks || 50);
          if (u.reload === 0 && u.ammo !== 0 && locked && tgtDist >= gun.minRange && tgtDist <= gun.maxRange) {
            order.fire = true;
          }
        } else if (isDirect && u.ammo !== 0) {
          const lead = computeLeadPoint(u, tgtMem, gun, false);
          const lx = lead[0], ly = lead[1];
          const aimAng = angleTo(u.x, u.y, lx, ly);
          order.aimAt = [lx, ly];

          const inRange = tgtDist <= gun.maxRange * 0.99;
          const losOk = inRange && hasDirectLOS(u.x, u.y, lx, ly, spec.eyeHeight || 5, tgt.kind === "drone" ? 38 : 3, false, true);
          ffBlocker = inRange && losOk ? findFriendlyBlocker(u, lx, ly, aliveUnits) : null;
          const tol = Math.max(4, Math.floor(gun.aimTolerance || 12));
          const aimed = Math.abs(angDiff(u.turret, aimAng)) <= tol;

          if (inRange && losOk && !ffBlocker && hasMoveDisp) {
            const brakeWin = u.kind === "mbt" ? 9 : u.kind === "apc" ? 6 : 4;
            if (u.reload <= brakeWin) {
              wantHaltToShoot = true;
              fireReadySoon = true;
            }
          }

          // Fire when essentially halted (spread <= 0.1 deg!)
          const speedOk = !hasMoveDisp || Math.abs(u.speed) <= (u.kind === "mbt" ? (tgtDist < FP * 8 ? 1600 : 300) : 1000);
          if (u.reload === 0 && inRange && losOk && !ffBlocker && aimed && speedOk) {
            order.fire = true;
          }
        } else if (isArty && u.ammo !== 0) {
          const lead = computeLeadPoint(u, tgtMem, gun, true);
          const ld = dist(u.x, u.y, lead[0], lead[1]);
          if (u.reload === 0 && ld >= gun.minRange && ld <= gun.maxRange) {
            order.fire = [lead[0] | 0, lead[1] | 0];
          } else if (spec.secondary && u.reload2 === 0 && tgtDist <= spec.secondary.maxRange) {
            order.aimAt = [tgtMem.x | 0, tgtMem.y | 0];
            order.fire = true;
          }
        } else if (gun.mode === "none" && spec.secondary) {
          if (tgtDist <= spec.secondary.maxRange && u.reload2 === 0) {
            const lead = computeLeadPoint(u, tgtMem, spec.secondary, false);
            const aimAng = angleTo(u.x, u.y, lead[0], lead[1]);
            if (Math.abs(angDiff(u.heading, aimAng)) <= (spec.secondary.aimTolerance || 102)) {
              if (!findFriendlyBlocker(u, lead[0], lead[1], aliveUnits)) order.fire = true;
            }
          }
        }
      } else if (isArty && u.reload === 0 && u.ammo !== 0) {
        let bestMem = null, bestAge = 71;
        for (let m = 0; m < memList.length; m++) {
          const e = memList[m];
          if (e.kind === "drone") continue;
          const age = tick - e.lastSeenTick;
          if (age <= 70 && age < bestAge) {
            const d = dist(u.x, u.y, e.x, e.y);
            if (d >= gun.minRange && d <= gun.maxRange) {
              bestAge = age;
              bestMem = e;
            }
          }
        }
        if (bestMem) {
          const lead = computeLeadPoint(u, bestMem, gun, true);
          const ld = dist(u.x, u.y, lead[0], lead[1]);
          if (ld >= gun.minRange && ld <= gun.maxRange) order.fire = [lead[0] | 0, lead[1] | 0];
        }
      }

      if (u.kind === "engineer" && u.charges) {
        if (u.charges.mine > 0 && tick - lastMineTick > 90 && isPassablePos(u.x, u.y)) {
          let nearObj = false;
          for (let k = 0; k < objs.length; k++) {
            if (dist(u.x, u.y, objs[k].x, objs[k].y) < objs[k].radius + FP * 4) { nearObj = true; break; }
          }
          let mineClose = false;
          const mines = o.mines || [];
          for (let k = 0; k < mines.length; k++) {
            if (dist(mines[k].x, mines[k].y, u.x, u.y) < FP * 3.5) { mineClose = true; break; }
          }
          if (nearObj && !mineClose) { order.ability = "mine"; lastMineTick = tick; }
        } else if (u.charges.smoke > 0 && tick - lastSmokeTick > 160 && hpNorm < 0.72 && threat.nearestEnemyDist < FP * 22) {
          order.ability = "smoke"; lastSmokeTick = tick;
        }
      }

      // ---------- 2. Movement ----------
      if (!o.canMove) {
        orders.push(order);
        continue;
      }

      // Priority A: Dodge incoming artillery
      const escape = computeIncomingEscape(u, incoming, artySplash);
      if (escape) {
        const mv = steerToAngle(u, spec, angleTo(0, 0, escape[0], escape[1]), 1.0, false, true);
        order.steer = mv.steer;
        order.throttle = mv.throttle;
        st.recoverTicks = 0;
        orders.push(order);
        continue;
      }

      // Priority B: Resupply at spawn if ammo empty
      if (u.ammo === 0) st.resupplying = true;
      else if (st.resupplying && u.ammo >= (u.kind === "mbt" ? 10 : u.kind === "artillery" ? 6 : 4)) st.resupplying = false;
      if (st.resupplying && u.kind !== "drone") {
        if (dist(u.x, u.y, spawnPt[0], spawnPt[1]) < resupplyR * 0.65) {
          order.throttle = 0;
          order.steer = 0;
        } else {
          const ang = followFlowPoint(spawnField, u.x, u.y, spawnPt[0], spawnPt[1]);
          const mv = steerToAngle(u, spec, ang, 1.0, false, false);
          order.steer = mv.steer;
          order.throttle = mv.throttle;
        }
        orders.push(order);
        continue;
      }

      // Priority C: Active unstick recovery timer (never flip sign every tick!)
      if (st.recoverTicks > 0 && !wantHaltToShoot) {
        st.recoverTicks--;
        const mv = steerToAngle(u, spec, st.recoverAng, 1.0, true, false);
        order.steer = mv.steer;
        order.throttle = mv.throttle;
        orders.push(order);
        continue;
      }

      // Trigger recovery if stuck against building/corner/unit
      if (!wantHaltToShoot && (st.blockedTicks >= 3 || st.stallTicks >= 14) && !insideObj) {
        const plan = pickUnstickPlan(u, assignedField, st.stuckSign);
        st.stuckSign = plan.sign;
        st.recoverAng = plan.ang;
        st.recoverTicks = 16;
        st.blockedTicks = 0;
        st.stallTicks = 0;
        const mv = steerToAngle(u, spec, st.recoverAng, 1.0, true, false);
        order.steer = mv.steer;
        order.throttle = mv.throttle;
        orders.push(order);
        continue;
      }

      // Priority D: Halt-to-shoot
      if (wantHaltToShoot) {
        order.throttle = 0;
        if (isIndependent) {
          order.steer = 0;
        } else if (tgtMem) {
          const lead = computeLeadPoint(u, tgtMem, gun, false);
          const diff = angDiff(u.turret, angleTo(u.x, u.y, lead[0], lead[1]));
          order.steer = Math.abs(diff) <= 45 ? 0 : clampInt((diff / spec.turnRate) * FP * 0.5, -FP, FP);
        }
        orders.push(order);
        continue;
      }

      // Priority E: Outgunned / Low-HP Retreat (skip if we're healthy enough and contesting the objective)
      const outgunned =
        threat.enemyThreat > 0 &&
        u.kind !== "drone" &&
        ((threat.enemyThreat > threat.friendlyPower * 1.48 && threat.nearestEnemyDist < FP * 24 && (!needPushObj || hpNorm < 0.55)) ||
          (hpNorm < 0.28 && threat.enemyThreat >= 0.8 && threat.nearestEnemyDist < FP * 22) ||
          (u.kind === "scout" && threat.nearestEnemy && threat.nearestEnemy.kind === "mbt" && threat.nearestEnemyDist < FP * 13 && hpNorm < 0.65));

      if (outgunned && !(fireReadySoon && hpNorm > 0.25)) {
        const retAng = followFlowPoint(spawnField, u.x, u.y, spawnPt[0], spawnPt[1]);
        const mv = steerToAngle(u, spec, retAng, 1.0, u.kind === "mbt" && threat.nearestEnemyDist < FP * 16, false);
        order.steer = mv.steer;
        order.throttle = mv.throttle;
        orders.push(order);
        continue;
      }

      // Priority F: Sidestep to clear friendly-fire lane
      if (ffBlocker && tgtMem) {
        const fireAng = angleTo(u.x, u.y, tgtMem.x, tgtMem.y);
        const blockerAng = angleTo(u.x, u.y, ffBlocker.x, ffBlocker.y);
        const sideSign = angDiff(fireAng, blockerAng) >= 0 ? -1 : 1;
        const mv = steerToAngle(u, spec, normAng(fireAng + sideSign * 1024), 0.9, false, true);
        order.steer = mv.steer;
        order.throttle = mv.throttle;
        orders.push(order);
        continue;
      }

      // Priority G: Drone orbit
      if (u.kind === "drone") {
        if (threat.nearestEnemy) {
          const ex = threat.nearestEnemy.x, ey = threat.nearestEnemy.y;
          const d = dist(u.x, u.y, ex, ey);
          const [minR, maxR] = getPreferredRange("drone", FP * 36);
          const baseAng = angleTo(ex, ey, u.x, u.y);
          const orbitAng = d < minR ? baseAng : d > maxR ? normAng(baseAng + HALF) : normAng(baseAng + 1024);
          const mv = steerToAngle(u, spec, orbitAng, 1.0, false, false);
          order.steer = mv.steer;
          order.throttle = mv.throttle;
        } else if (assignedObj) {
          const mv = steerToAngle(u, spec, angleTo(u.x, u.y, assignedObj.x, assignedObj.y), 1.0, false, false);
          order.steer = mv.steer;
          order.throttle = mv.throttle;
        }
        orders.push(order);
        continue;
      }

      // Priority H: Objective Push vs Preferred Range
      let wantAng = null;
      let wantThrottle = 1.0;
      let allowRev = false;
      let useFlow = false;

      const mustPushObj = assignedObj !== null && needPushObj && !insideObj && u.kind !== "artillery" && u.kind !== "missile";
      if (mustPushObj) {
        wantAng = followFlowPoint(assignedField, u.x, u.y, assignedObj.x, assignedObj.y);
        wantThrottle = 1.0;
        useFlow = true;
      } else if (tgt && tgtMem && u.kind !== "engineer") {
        const [minPref, maxPref] = getPreferredRange(u.kind, gun.maxRange || FP * 16);
        const losOk = isArty || isMissile || hasDirectLOS(u.x, u.y, tgtMem.x, tgtMem.y, spec.eyeHeight || 5, tgt.kind === "drone" ? 38 : 3, false, true);
        if (!insideObj && tgtDist < minPref) {
          wantAng = angleTo(tgtMem.x, tgtMem.y, u.x, u.y);
          wantThrottle = 0.85;
          allowRev = isIndependent && tgtDist < minPref * 0.9;
        } else if (!insideObj && !losOk && tgtDist < (gun.maxRange || FP * 20) * 1.1) {
          wantAng = assignedField ? followFlowPoint(assignedField, u.x, u.y, tgtMem.x, tgtMem.y) : normAng(angleTo(u.x, u.y, tgtMem.x, tgtMem.y) + st.stuckSign * 900);
          wantThrottle = 0.9;
          useFlow = Boolean(assignedField);
        } else if (!insideObj && tgtDist > maxPref && !isArty) {
          wantAng = angleTo(u.x, u.y, tgtMem.x, tgtMem.y);
          wantThrottle = 1.0;
        }
      }

      if (wantAng === null && assignedObj) {
        const dObj = dist(u.x, u.y, assignedObj.x, assignedObj.y);
        const holdR = u.kind === "artillery" ? FP * 26 : assignedObj.radius * 0.58;
        if (dObj > holdR) {
          wantAng = followFlowPoint(assignedField, u.x, u.y, assignedObj.x, assignedObj.y);
          wantThrottle = 1.0;
          useFlow = true;
        } else {
          order.throttle = 0;
          if (threat.nearestEnemy && u.kind === "mbt") {
            const dHead = angDiff(u.heading, angleTo(u.x, u.y, threat.nearestEnemy.x, threat.nearestEnemy.y));
            order.steer = Math.abs(dHead) > 120 ? clampInt((dHead / spec.turnRate) * FP, -FP, FP) : 0;
          } else {
            order.steer = 0;
          }
          orders.push(order);
          continue;
        }
      }

      if (wantAng !== null) {
        // Gentle unit separation ONLY when not tightly navigating beside a wall
        if (!useFlow || dist(u.x, u.y, assignedObj ? assignedObj.x : u.x, assignedObj ? assignedObj.y : u.y) > FP * 3) {
          const tx = u.x >> 16, ty = u.y >> 16;
          const tightLane = !isPassableTile(tx - 1, ty) || !isPassableTile(tx + 1, ty) || !isPassableTile(tx, ty - 1) || !isPassableTile(tx, ty + 1);
          if (!tightLane) {
            let sx = Math.cos(wantAng * ANG_TO_RAD);
            let sy = Math.sin(wantAng * ANG_TO_RAD);
            for (let j = 0; j < aliveUnits.length; j++) {
              const f = aliveUnits[j];
              if (f.id === u.id || f.kind === "drone") continue;
              const fd = dist(u.x, u.y, f.x, f.y);
              if (fd > 1 && fd < FP * 2.5) {
                const push = ((FP * 2.5 - fd) / (FP * 2.5)) * 0.65;
                sx += ((u.x - f.x) / fd) * push;
                sy += ((u.y - f.y) / fd) * push;
              }
            }
            wantAng = angleTo(0, 0, sx, sy);
          }
        }
        const mv = steerToAngle(u, spec, wantAng, wantThrottle, allowRev, !useFlow);
        order.steer = mv.steer;
        order.throttle = mv.throttle;
      } else {
        order.throttle = 0;
      }

      orders.push(order);
    }

    return { units: orders };
  },
};
