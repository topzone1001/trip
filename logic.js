// ส่วนคำนวณล้วน ไม่แตะหน้าจอ/เน็ต — ทดสอบด้วย: node test.js
var Trip = (function () {
  const R = Math.PI / 180;
  // เกณฑ์ปรับได้ (วัดเทียบ กทม.-เขาใหญ่ กับ เชียงใหม่-ปาย เมื่อ 3 ธ.ค. 2569)
  const CFG = { curvyDegPerKm: 400, steepPct: 8, chunkKm: 150 };

  const CLASSES = {
    toll: { label: 'ทางด่วน/มอเตอร์เวย์', color: '#ee7fac', w: 7 },
    main: { label: 'ทางหลัก', color: '#1b5fb0', w: 7 },
    second: { label: 'ทางรอง', color: '#f2a600', w: 6 },
    rural: { label: 'ทางชนบท/ท้องถิ่น', color: '#8a5a00', w: 5 },
  };
  const RURAL_REF = /^[ก-ฮ]{2}\.\s?\d{4}/; // เลขกรมทางหลวงชนบท เช่น ปจ.4005
  const BAD_SURFACE = new Set(['unpaved', 'gravel', 'fine_gravel', 'dirt', 'ground', 'earth', 'sand', 'mud', 'compacted', 'grass', 'rock', 'pebblestone', 'cobblestone', 'unhewn_cobblestone']);
  const BAD_SMOOTH = new Set(['bad', 'very_bad', 'horrible', 'very_horrible', 'impassable']);

  function dist(a, b) { // กม.
    const x = (b[1] - a[1]) * R * Math.cos((a[0] + b[0]) / 2 * R), y = (b[0] - a[0]) * R;
    return 6371 * Math.hypot(x, y);
  }
  function decode(s) { // polyline6 → [[lat,lon],...]
    let i = 0, a = 0, o = 0; const out = [];
    const n = () => { let b, sh = 0, x = 0; do { b = s.charCodeAt(i++) - 63; x |= (b & 31) << sh; sh += 5; } while (b >= 32); return x & 1 ? ~(x >> 1) : x >> 1; };
    while (i < s.length) { a += n(); o += n(); out.push([a / 1e6, o / 1e6]); }
    return out;
  }
  function cumKm(pts) { const c = [0]; for (let i = 1; i < pts.length; i++) c.push(c[i - 1] + dist(pts[i - 1], pts[i])); return c; }
  function chunk(pts, max = CFG.chunkKm) { // เซิร์ฟเวอร์วิเคราะห์ได้ครั้งละ ≤ 200 กม.
    const out = []; let cur = [pts[0]], d = 0;
    for (let i = 1; i < pts.length; i++) {
      d += dist(pts[i - 1], pts[i]); cur.push(pts[i]);
      if (d >= max && i < pts.length - 1) { out.push(cur); cur = [pts[i]]; d = 0; }
    }
    if (cur.length > 1) out.push(cur);
    return out;
  }
  function classify(e, tags = {}) {
    if (e.road_class === 'motorway') return 'toll';
    if (e.road_class === 'trunk' || e.road_class === 'primary') return 'main'; // ถนนใหญ่ของ ทช. เช่นราชพฤกษ์ ก็ยังเป็นทางหลัก
    const refs = [...(e.names || []), ...(tags.ref || '').split(';')];
    if (refs.some(n => RURAL_REF.test(n.trim()))) return 'rural';
    return e.road_class === 'secondary' ? 'second' : 'rural';
  }
  // ok = มีคนระบุว่าลาดยาง/คอนกรีต · bad = ลูกรัง/ขรุขระ · unknown = ไม่มีใครระบุ (ห้ามเดาว่าดี)
  function condition(e, tags) {
    if (e.unpaved || (tags && (BAD_SURFACE.has(tags.surface) || BAD_SMOOTH.has(tags.smoothness)))) return 'bad';
    return tags && (tags.surface || tags.smoothness) ? 'ok' : 'unknown';
  }
  function curvyRanges(pts, min = CFG.curvyDegPerKm) { // หน้าต่างละ ~1 กม. ที่องศาเลี้ยวรวมเกินเกณฑ์
    const brg = (a, b) => Math.atan2((b[1] - a[1]) * Math.cos(a[0] * R), b[0] - a[0]) / R;
    const out = []; let turn = 0, pb = null, last = pts[0], km = 0, start = 0;
    for (let i = 1; i < pts.length; i++) {
      km += dist(pts[i - 1], pts[i]);
      if (dist(last, pts[i]) < 0.015) continue; // จุดชิดกันเกินไปทำให้มุมเพี้ยน
      const b = brg(last, pts[i]);
      if (pb !== null) { const x = Math.abs(b - pb); turn += x > 180 ? 360 - x : x; }
      pb = b; last = pts[i];
      if (km - start >= 1) { if (turn / (km - start) >= min) out.push([start, km]); start = km; turn = 0; }
    }
    return out;
  }
  function merge(ranges, gap = 1.5) {
    const out = [];
    for (const [a, b] of [...ranges].sort((x, y) => x[0] - y[0])) {
      const l = out[out.length - 1];
      if (l && a - l[1] <= gap) l[1] = Math.max(l[1], b); else out.push([a, b]);
    }
    return out;
  }
  function slice(pts, cum, a, b) { return pts.filter((_, i) => cum[i] >= a - 1e-6 && cum[i] <= b + 1e-6); }

  // edges: มี a,b = ช่วง กม. บนเส้นทาง · ways: Map(way_id → tags) หรือ null ถ้ายังโหลดไม่ได้
  function analyse(pts, edges, ways) {
    const km = { toll: 0, main: 0, second: 0, rural: 0 }, cond = { ok: 0, bad: 0, unknown: 0 };
    const raw = { bad: [], steep: [], ferry: [] }, roads = [];
    let steepKm = 0;
    for (const e of edges) {
      const len = e.b - e.a, tags = ways && ways.get(e.way_id);
      if (e.use === 'ferry') { raw.ferry.push([e.a, e.b]); continue; }
      const c = e.cls = classify(e, tags || {});
      km[c] += len;
      const q = condition(e, tags); cond[q] += len;
      if (q === 'bad') raw.bad.push([e.a, e.b]);
      if (Math.abs(e.weighted_grade || 0) >= CFG.steepPct) { raw.steep.push([e.a, e.b]); steepKm += len; }
      const name = (e.names || []).slice(0, 2).join(' · ') || '(ไม่มีชื่อ)', l = roads[roads.length - 1];
      if (l && l.cls === c && (l.name === name || len < 0.3)) l.b = e.b; else roads.push({ cls: c, name, a: e.a, b: e.b });
    }
    const curvy = curvyRanges(pts);
    const warn = [];
    const add = (type, rs, min = 0) => merge(rs).forEach(([a, b]) => b - a >= min && warn.push({ type, a, b }));
    add('ferry', raw.ferry); add('bad', raw.bad); add('steep', raw.steep, 0.3); add('curvy', curvy);
    return {
      km, cond, steepKm, curvyKm: curvy.reduce((s, r) => s + r[1] - r[0], 0),
      roads: roads.filter(r => r.b - r.a >= 1), warn: warn.sort((x, y) => x.a - y.a),
    };
  }
  // legsSec[i] = เวลาขับไปจุดที่ i · stayH = ชั่วโมงที่อยู่จุดนั้น · buf = % เผื่อรถติด
  function schedule(depart, legsSec, stays, buf) {
    let t = new Date(depart).getTime();
    return legsSec.map((s, i) => {
      t += s * 1000 * (1 + (buf || 0) / 100); const arrive = new Date(t);
      t += (stays[i] || 0) * 3600e3; return { arrive, leave: new Date(t) };
    });
  }
  // เวลาออกช้าสุดที่ทุกจุดยังทัน "ต้องถึงก่อน" (ไม่มีจุดไหนตั้งไว้ = null)
  function latestDepart(depart, sch, bys) {
    const slack = sch.flatMap((s, i) => bys[i] ? [new Date(bys[i]) - s.arrive] : []);
    return slack.length ? new Date(Math.floor((new Date(depart).getTime() + Math.min(...slack)) / 6e4) * 6e4) : null;
  }
  function cleanPlan(p) { // ลิงก์แผนมาจากคนอื่นได้ = ข้อมูลไม่น่าเชื่อถือ
    const when = t => /^\d{4}-\d\d-\d\dT\d\d:\d\d$/.test(t) ? t : '';
    const place = s => {
      const lat = parseFloat(s.lat), lon = parseFloat(s.lon);
      if (!(Math.abs(lat) <= 90 && Math.abs(lon) <= 180)) throw new Error('พิกัดไม่ถูกต้อง');
      return { name: String(s.name), lat, lon, stay: Math.max(0, +s.stay || 0), by: when(s.by) };
    };
    return { origin: p.origin ? place(p.origin) : null, stops: (p.stops || []).map(place), depart: when(p.depart), buf: p.buf >= 0 ? +p.buf : 10 };
  }
  function nearest(pts, p) { let d = Infinity, i = 0; pts.forEach((q, k) => { const x = dist(q, p); if (x < d) { d = x; i = k; } }); return { i, d }; }
  // แทรกจุดแวะให้อยู่ถูกลำดับบนเส้นทาง แต่ไม่เลยปลายทางสุดท้าย
  function insertAt(pts, stops, p) {
    const at = nearest(pts, p).i;
    const k = stops.findIndex(s => nearest(pts, [s.lat, s.lon]).i >= at);
    return k < 0 ? Math.max(0, stops.length - 1) : k;
  }
  return { CFG, CLASSES, dist, decode, cumKm, chunk, classify, condition, curvyRanges, merge, slice, analyse, schedule, latestDepart, cleanPlan, nearest, insertAt };
})();
if (typeof module !== 'undefined') module.exports = Trip;
