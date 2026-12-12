/* frontier-dash frontend.
   ONE generic panel renderer + ONE generic diff merger, both driven purely by the
   backend's ChartDelta contract. Adding a chart on the backend needs no JS here.
   All URLs are relative, so the page works at any host, port or proxy subpath. */
(function () {
  'use strict';

  const DIFF_EVERY_SEC = 60;
  const $ = (sel) => document.querySelector(sel);
  const el = (tag, attrs = {}, ...kids) => {
    const n = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs)) {
      if (k === 'class') n.className = v; else if (k === 'text') n.textContent = v; else n.setAttribute(k, v);
    }
    for (const k of kids) if (k != null) n.append(k);
    return n;
  };

  const S = {
    runs: [], run: null, baseline: '', target: null, bucket: null, bucketPinned: false,
    theme: localStorage.getItem('fdash.theme') || 'dark',
    paused: false, countdown: DIFF_EVERY_SEC,
    gen: null, rev: null, cursor: null,
    models: new Map(), charts: new Map(), layoutKey: '',
    // User zoom per time chart ({startValue, endValue} in epoch ms); kept across refreshes.
    timeZoom: new Map(),
    lastBytes: 0, lastAt: null,
  };

  // ---------- URL hash state (shareable, relative) ----------
  function readHash() {
    const h = new URLSearchParams(location.hash.slice(1));
    S.run = h.get('run') || null;
    S.target = h.get('target') || null;
    S.baseline = h.get('baseline') || '';
    const b = parseInt(h.get('bucket') || '', 10);
    if ([60, 300, 900].includes(b)) { S.bucket = b; S.bucketPinned = true; }
  }
  function writeHash() {
    const h = new URLSearchParams();
    if (S.run) h.set('run', S.run);
    if (S.target) h.set('target', S.target);
    if (S.baseline) h.set('baseline', S.baseline);
    if (S.bucketPinned && S.bucket) h.set('bucket', String(S.bucket));
    history.replaceState(null, '', '#' + h.toString());
  }

  // ---------- fetch ----------
  async function api(path) {
    const res = await fetch(path, { credentials: 'same-origin', cache: 'no-store' });
    const body = await res.text();
    S.lastBytes = body.length;
    if (res.status === 401) throw new Error('unauthorized — open this page once as ./?token=<token>');
    if (!res.ok) throw new Error('HTTP ' + res.status + ' for ' + path);
    return JSON.parse(body);
  }
  function viewParams(extra) {
    // No bucket until the first snapshot: the server then picks one from the run span.
    const p = new URLSearchParams(S.bucket ? { bucket_sec: String(S.bucket) } : {});
    if (S.target) p.set('target', S.target);
    if (S.baseline) p.set('baseline', S.baseline);
    for (const [k, v] of Object.entries(extra || {})) if (v != null) p.set(k, String(v));
    return p.toString();
  }

  // ---------- formatting ----------
  const pad = (n) => String(n).padStart(2, '0');
  function fmtTime(ms) {
    const d = new Date(ms);
    return d.getFullYear() + '-' + pad(d.getMonth() + 1) + '-' + pad(d.getDate()) + ' ' + pad(d.getHours()) + ':' + pad(d.getMinutes());
  }
  function fmtNum(v) {
    if (v == null || Number.isNaN(v)) return '—';
    const a = Math.abs(v);
    if (a >= 1000) return v.toLocaleString('en-US', { maximumFractionDigits: 0 });
    if (a >= 10) return v.toFixed(1);
    return v.toFixed(3).replace(/\.?0+$/, '') || '0';
  }
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);

  // ---------- generic diff merger ----------
  /** Merge a ChartDelta into the stored model (pure function of the contract). */
  function mergeDelta(model, delta) {
    if (!model || delta.mode === 'full') return structuredClone(delta);
    const out = { ...model, ...delta, series: model.series.map((s) => ({ ...s, data: s.data.slice() })) };
    for (const ds of delta.series) {
      const cur = out.series.find((s) => s.name === ds.name);
      if (!cur) { out.series.push(structuredClone(ds)); continue; }
      Object.assign(cur, { ...ds, data: cur.data });
      if (ds.data.length === 0) continue;
      const firstX = ds.data[0][0];
      cur.data = cur.data.filter((p) => p[0] < firstX).concat(ds.data);
    }
    out.mark_lines = delta.mark_lines;
    return out;
  }
  window.FrontierDash = { mergeDelta };

  // ---------- generic panel renderer ----------
  function buildOption(m, opts = {}) {
    const isTime = m.x_axis.type === 'time';
    const horizontal = !isTime && !!m.horizontal;
    let cats = null;
    if (!isTime) {
      const seen = [];
      for (const s of m.series) for (const p of s.data) if (!seen.includes(String(p[0]))) seen.push(String(p[0]));
      if (!horizontal && seen.every((c) => c !== '' && !Number.isNaN(Number(c)))) seen.sort((a, b) => Number(a) - Number(b));
      cats = seen;
    }
    // Value axes. Right-hand axes: the inner one's name ends at its axis line, outer
    // ones start at theirs, so names never collide; offsets come from the contract.
    const maxRightOffset = Math.max(0, ...m.y_axes.filter((a) => a.position === 'right').map((a) => a.offset || 0));
    const valueAxes = m.y_axes.map((a, i) => ({
      type: 'value', name: a.name, nameGap: horizontal ? 18 : 10,
      nameLocation: horizontal ? 'middle' : 'end',
      position: horizontal ? (a.position === 'right' ? 'top' : 'bottom') : a.position,
      offset: a.offset || 0,
      nameTextStyle: horizontal ? {} : { align: a.position === 'right' ? ((a.offset || 0) > 0 ? 'left' : 'right') : 'left' },
      min: a.min, max: m.percent && i === 0 ? 100 : a.max,
      // Bars must start at zero; only time-series lines may zoom to their data range.
      scale: isTime && a.min == null,
      splitLine: { show: i === 0 }, alignTicks: false,
    }));
    const axisKey = horizontal ? 'xAxisIndex' : 'yAxisIndex';
    const fill = parseFloat(TM.css('--tm-chart-fill-opacity')) || 0.2;
    const series = m.series.map((s, i) => {
      const base = {
        name: s.name, type: s.type, [axisKey]: Math.min(s.y_axis, valueAxes.length - 1),
        stack: s.stack || undefined, connectNulls: false, animation: false,
        data: isTime ? s.data.map((p) => [p[0], p[1]].concat(p.slice(2)))
          : cats.map((c) => { const p = s.data.find((q) => String(q[0]) === c); return p ? p[1] : null; }),
      };
      if (s.type === 'line') {
        base.lineStyle = { type: s.style, width: s.area ? 1 : 1.6 };
        base.showSymbol = !isTime;
        base.symbol = i % 2 ? 'emptyRect' : 'rect';
        base.symbolSize = 5;
        if (s.area) base.areaStyle = { opacity: fill };
      }
      return base;
    });
    // Mark lines go on the first series bound to the matching value axis.
    for (const ml of m.mark_lines || []) {
      const idx = ml.axis === 'x' ? 0 : Math.max(0, series.findIndex((s) => s[axisKey] === ml.y_axis));
      const target = series[idx] || series[0];
      if (!target) continue;
      const t = TM.tone(ml.tone);
      const key = (ml.axis === 'x') !== horizontal ? 'xAxis' : 'yAxis';
      target.markLine = target.markLine || { symbol: 'none', animation: false, data: [] };
      target.markLine.data.push({
        [key]: ml.value, name: ml.label,
        lineStyle: { color: t.color, type: t.type, width: 1 },
        label: ml.axis === 'x'
          ? { show: false, formatter: ml.label }
          : { show: true, position: 'insideEndTop', formatter: ml.label, color: t.color, fontFamily: TM.css('--tm-font-mono'), fontSize: 10 },
        emphasis: { label: { show: true, formatter: ml.label } },
      });
    }
    const extraOf = Object.fromEntries(m.series.map((s) => [s.name, s.extra_dims || []]));
    // Named categories always show every label (never thinned out by ECharts).
    const catAxis = { type: 'category', data: cats, name: m.x_axis.name, nameLocation: 'end', nameGap: 4, axisLabel: { interval: 0, hideOverlap: false } };
    // Long horizontal category lists: show the first N rows, scroll the rest with a thin slider
    // (wheel scrolls too in the zoom dialog; in a cell the wheel keeps scrolling the page).
    const visible = opts.zoomed ? 20 : 8;
    const scrollCats = horizontal && cats.length > visible;
    const first = scrollCats ? Math.max(0, Math.min(opts.catStart || 0, cats.length - visible)) : 0;
    const win = { yAxisIndex: 0, startValue: first, endValue: first + visible - 1, zoomLock: true, filterMode: 'filter' };
    const catWindow = !scrollCats ? [] : [
      { type: 'inside', ...win, zoomOnMouseWheel: false, moveOnMouseWheel: !!opts.zoomed, moveOnTouch: true },
      { type: 'slider', ...win, right: 6, width: 10, showDetail: false, brushSelect: false, showDataShadow: false },
    ];
    return {
      // Always a single scrolling row, so legends never wrap onto axis names in narrow cells.
      // Right inset leaves room for the cell's expand button.
      legend: { type: 'scroll', data: m.series.map((s) => s.name), right: opts.zoomed ? 8 : 40 },
      grid: horizontal
        ? { left: 8, right: scrollCats ? 34 : 24, top: m.y_axes.some((a) => a.position === 'right') ? 72 : 50, bottom: 34, containLabel: true }
        : { right: 50 + maxRightOffset, bottom: opts.zoomed && isTime ? 64 : 26 },
      tooltip: {
        trigger: 'axis', confine: true, axisPointer: { type: isTime ? 'line' : 'shadow' },
        formatter: (items) => {
          if (!items.length) return '';
          const head = isTime ? fmtTime(items[0].value[0]) : esc(m.x_axis.name + ' ' + items[0].axisValue);
          const rows = items.filter((it) => (isTime ? it.value[1] : it.value) != null).map((it) => {
            const v = isTime ? it.value[1] : it.value;
            const ex = isTime ? (extraOf[it.seriesName] || []).map((d, k) => d + '=' + fmtNum(it.value[2 + k])).join(' ') : '';
            const shown = m.id === 'certified_closure'
              ? (it.seriesIndex === 0 ? v.toFixed(8) + '%' : v.toPrecision(6)) : fmtNum(v);
            return it.marker + esc(it.seriesName) + ': <b>' + shown + (m.percent && m.series[it.seriesIndex].y_axis === 0 ? '%' : '') + '</b>' + (ex ? ' <span style="opacity:.75">' + esc(ex) + '</span>' : '');
          });
          return '<div style="font-weight:600;margin-bottom:2px">' + head + '</div>' + rows.join('<br>');
        },
      },
      xAxis: isTime ? { type: 'time' } : horizontal ? valueAxes : catAxis,
      // Horizontal: category labels are self-explanatory; an axis name would collide with the top value axis.
      yAxis: horizontal ? { ...catAxis, name: '', inverse: true } : valueAxes,
      dataZoom: !isTime ? catWindow
        : (opts.zoomed
          ? [{ type: 'inside', filterMode: 'none' }, { type: 'slider', filterMode: 'none', bottom: 12, height: 20, showDetail: false, brushSelect: false }]
          : [{ type: 'inside', filterMode: 'none' }]).map((z) => (opts.window ? { ...z, ...opts.window } : z)),
      series,
    };
  }

  // First visible category row of a scrolled horizontal chart, so refreshes keep the scroll position.
  function catStart(chart) {
    let dz;
    try { dz = chart.getOption().dataZoom; } catch { return 0; } // fresh chart: no option yet
    return dz && dz[0] && dz[0].yAxisIndex != null && [].concat(dz[0].yAxisIndex)[0] === 0 ? dz[0].startValue || 0 : 0;
  }

  // Current time-axis zoom window of a chart, or null when it shows the full range.
  function timeWindow(chart) {
    let dz;
    try { dz = chart.getOption().dataZoom; } catch { return null; }
    const z = dz && dz[0];
    if (!z || z.yAxisIndex != null && [].concat(z.yAxisIndex).length) return null;
    if ((z.start == null || z.start <= 0.001) && (z.end == null || z.end >= 99.999)) return null;
    return z.startValue != null && z.endValue != null ? { startValue: z.startValue, endValue: z.endValue } : null;
  }

  // Remember the user's zoom so data refreshes keep it (until "Reset view").
  function trackZoom(id, chart) {
    chart.on('datazoom', () => {
      const m = S.models.get(id);
      if (!m || m.x_axis.type !== 'time') return;
      const w = timeWindow(chart);
      if (w) S.timeZoom.set(id, w); else S.timeZoom.delete(id);
    });
  }

  function render(id) {
    const m = S.models.get(id), chart = S.charts.get(id);
    if (!m || !chart) return;
    chart.setOption(buildOption(m, { catStart: catStart(chart), window: S.timeZoom.get(id) }),
      { replaceMerge: ['series', 'xAxis', 'yAxis', 'dataZoom'] });
    const notes = document.querySelector('[data-notes="' + id + '"]');
    if (notes) notes.textContent = (m.notes || []).join(' · ');
    if (S.zoom && S.zoom.id === id) renderZoom();
  }

  // ---------- zoom: one chart enlarged in a modal dialog ----------
  const EXPAND_ICON = '<svg viewBox="0 0 16 16" width="14" height="14" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="square">'
    + '<path d="M2 6V2h4M10 2h4v4M14 10v4h-4M6 14H2v-4"/></svg>';

  function openZoom(id) {
    const m = S.models.get(id);
    const dlg = $('#zoom');
    if (!m || !dlg) return;
    closeZoom();
    $('#zoom-title').textContent = m.title;
    dlg.showModal();
    S.zoom = { id, chart: TM.init($('#zoom-chart')), fresh: true };
    trackZoom(id, S.zoom.chart); // zooming in the dialog also zooms the cell
    renderZoom();
  }

  function renderZoom() {
    const m = S.models.get(S.zoom.id);
    if (!m) return;
    const horizontal = m.x_axis.type !== 'time' && m.horizontal;
    // Time charts: start from the cell's zoom; afterwards the dialog keeps its own window.
    const window = S.zoom.fresh ? S.timeZoom.get(S.zoom.id) : undefined;
    S.zoom.fresh = false;
    S.zoom.chart.setOption(buildOption(m, { zoomed: true, catStart: catStart(S.zoom.chart), window }),
      { replaceMerge: ['series', 'xAxis', 'yAxis'].concat(horizontal ? ['dataZoom'] : []) });
    $('#zoom-notes').textContent = (m.notes || []).join(' · ');
  }

  function closeZoom() {
    if (!S.zoom) return;
    const id = S.zoom.id;
    TM.dispose(S.zoom.chart);
    S.zoom = null;
    const dlg = $('#zoom');
    if (dlg.open) dlg.close();
    render(id); // the cell picks up a zoom made in the dialog
  }

  // Back to the default view: full time range, every series shown, category lists scrolled to the top.
  function resetView() {
    S.timeZoom.clear();
    for (const [id, chart] of S.charts) {
      chart.clear();
      render(id);
    }
    if (S.zoom) {
      S.zoom.chart.clear();
      S.zoom.fresh = true;
      renderZoom();
    }
  }

  // ---------- layout: one panel per group, one cell per chart ----------
  function buildLayout(charts) {
    const key = charts.map((c) => c.group + ':' + c.id).join('|');
    if (key === S.layoutKey) return;
    for (const c of S.charts.values()) TM.dispose(c);
    S.charts.clear();
    const root = $('#panels');
    root.replaceChildren();
    const groups = [];
    for (const c of charts) {
      let g = groups.find((x) => x.name === c.group);
      if (!g) groups.push((g = { name: c.group, charts: [] }));
      g.charts.push(c);
    }
    for (const g of groups) {
      const body = el('div', { class: 'tm-panel__body' });
      const panel = el('section', { class: 'tm-panel' + (g.charts.length >= 2 ? ' tm-panel--wide' : '') },
        el('header', { class: 'tm-panel__head' }, el('span', { text: g.charts[0].title }),
          g.charts.length > 1 ? el('small', { text: g.charts.slice(1).map((c) => c.title).join(' · ') }) : null),
        body);
      for (const [i, c] of g.charts.entries()) {
        const box = el('div', { class: 'tm-chart', 'data-chart': c.id });
        const zoom = el('button', { type: 'button', class: 'tm-icon-btn tm-cell__zoom', 'aria-label': 'Expand chart: ' + c.title });
        zoom.innerHTML = EXPAND_ICON;
        zoom.addEventListener('click', () => openZoom(c.id));
        const cell = el('div', { class: 'tm-cell' }, i > 0 ? el('div', { class: 'tm-cell__title', text: c.title }) : null,
          el('div', { class: 'tm-cell__notes', 'data-notes': c.id }), zoom, box);
        body.append(cell);
      }
      root.append(panel);
    }
    // init after insertion so sizes are known
    for (const box of root.querySelectorAll('[data-chart]')) {
      const chart = TM.init(box);
      S.charts.set(box.dataset.chart, chart);
      trackZoom(box.dataset.chart, chart);
    }
    S.layoutKey = key;
  }

  // ---------- KPI strip (generic list from backend) ----------
  function renderKpis(kpis) {
    const strip = $('#kpis');
    strip.replaceChildren(...(kpis || []).map((k) => el('div', { class: 'tm-kpi', 'data-tone': k.tone, 'data-key': k.key },
      el('div', { class: 'tm-label', text: k.label }),
      el('div', { class: 'tm-kpi__value' }, el('span', { class: 'tm-mark', 'aria-hidden': 'true' }), k.value),
      el('div', { class: 'tm-kpi__sub', text: k.sub, title: k.title || k.sub }))));
  }

  function setStatus(text, isError) {
    const s = $('#status');
    s.textContent = text;
    s.style.color = isError ? 'var(--tm-danger)' : '';
  }

  // ---------- data flow ----------
  // Empty state: no run is watched yet. Never request `/api/runs/null/...`; the diff timer
  // keeps calling loadRuns() so the page recovers on its own once a run directory appears.
  function showNoRuns(watch) {
    S.run = null; S.target = null; S.gen = null; S.rev = null; S.cursor = null;
    for (const c of S.charts.values()) TM.dispose(c);
    S.charts.clear(); S.models.clear(); S.layoutKey = '';
    for (const id of ['#run', '#baseline', '#target']) fillSelect($(id), [], null);
    $('#kpis').replaceChildren();
    const w = watch || {};
    const lines = ['No runs found yet.'];
    if (w.runs_root && !w.runs_root_exists) lines.push('--runs-root ' + w.runs_root + ' does not exist. Check the path (relative paths resolve against the directory frontier-dash was started from).');
    else if (w.runs_root) lines.push('Watching ' + w.runs_root + ' for subdirectories with state.json, status_history.jsonl or verified_*.jsonl.');
    lines.push('This page checks again every ' + DIFF_EVERY_SEC + ' s.');
    $('#panels').replaceChildren(el('div', { class: 'tm-state' }, ...lines.map((t) => el('p', { text: t }))));
    setStatus('no runs', true);
  }

  async function loadRuns() {
    const d = await api('./api/runs');
    S.runs = d.runs;
    if (!S.runs.length) { showNoRuns(d.watch); return false; }
    if (!S.runs.find((r) => r.id === S.run)) S.run = S.runs[0].id;
    fillSelect($('#run'), S.runs.map((r) => [r.id, r.label]), S.run);
    fillSelect($('#baseline'), [['', '— none —']].concat(S.runs.filter((r) => r.id !== S.run).map((r) => [r.id, r.label])), S.baseline);
    const run = S.runs.find((r) => r.id === S.run);
    if (!run.targets.includes(S.target)) S.target = run.active_target || run.targets[0] || null;
    fillSelect($('#target'), run.targets.map((t) => [t, t]), S.target);
    return true;
  }

  async function loadAll() {
    if (await loadRuns()) await snapshot();
  }

  function fillSelect(sel, opts, value) {
    sel.replaceChildren(...opts.map(([v, label]) => el('option', { value: v, text: label })));
    sel.value = value == null ? '' : value;
    TMSelect.sync(sel);
  }

  async function snapshot() {
    setStatus('loading…');
    const d = await api('./api/runs/' + encodeURIComponent(S.run) + '/snapshot?' + viewParams());
    S.target = d.target_id; S.gen = d.gen; S.rev = d.data_rev; S.cursor = d.cursor;
    S.bucket = d.bucket_sec;
    setSegPressed('#bucket', S.bucket);
    writeHash();
    buildLayout(d.charts);
    S.models.clear();
    for (const c of d.charts) { S.models.set(c.id, c); render(c.id); }
    renderKpis(d.kpis);
    S.lastAt = new Date();
    setStatus('snapshot ' + (S.lastBytes / 1024).toFixed(1) + ' KB · rev ' + S.rev + ' · ' + fmtTime(S.lastAt.getTime()));
  }

  async function diff() {
    if (!S.run || S.gen == null) return loadAll(); // no run loaded yet: retry discovery
    const d = await api('./api/runs/' + encodeURIComponent(S.run) + '/diff?' + viewParams({
      gen: S.gen, since_rev: S.rev, since_bucket_ts: S.cursor && S.cursor.last_bucket_ts,
    }));
    if (d.reset) return snapshot();
    S.lastAt = new Date();
    if (d.unchanged) {
      setStatus('idle diff ' + S.lastBytes + ' B · rev ' + S.rev + ' · ' + fmtTime(S.lastAt.getTime()));
      return;
    }
    S.rev = d.data_rev; S.cursor = d.cursor;
    for (const c of d.charts) { S.models.set(c.id, mergeDelta(S.models.get(c.id), c)); }
    if (d.charts.some((c) => !S.charts.has(c.id))) buildLayout([...S.models.values()]);
    for (const c of d.charts) render(c.id);
    renderKpis(d.kpis);
    setStatus('diff ' + (S.lastBytes / 1024).toFixed(1) + ' KB · rev ' + S.rev + ' · ' + fmtTime(S.lastAt.getTime()));
  }

  async function guarded(fn) {
    try { await fn(); } catch (e) { setStatus(String(e.message || e), true); }
  }

  // ---------- controls ----------
  function setTheme(t) {
    document.documentElement.classList.add('tm-theme-switching');
    document.documentElement.dataset.tmTheme = t;
    localStorage.setItem('fdash.theme', t);
    S.theme = t;
    for (const b of document.querySelectorAll('#theme button')) b.setAttribute('aria-pressed', String(b.dataset.v === t));
    TM.refresh();
    for (const id of S.models.keys()) render(id);
    requestAnimationFrame(() => document.documentElement.classList.remove('tm-theme-switching'));
  }

  function setSegPressed(id, value) {
    for (const b of document.querySelectorAll(id + ' button')) b.setAttribute('aria-pressed', String(b.dataset.v === String(value)));
  }

  function bindSeg(id, current, onPick) {
    const seg = $(id);
    for (const b of seg.querySelectorAll('button')) {
      b.setAttribute('aria-pressed', String(b.dataset.v === String(current)));
      b.addEventListener('click', () => {
        for (const o of seg.querySelectorAll('button')) o.setAttribute('aria-pressed', String(o === b));
        onPick(b.dataset.v);
      });
    }
  }

  function tick() {
    if (!S.paused) {
      S.countdown -= 1;
      if (S.countdown <= 0) { S.countdown = DIFF_EVERY_SEC; guarded(diff); }
    }
    $('#countdown').textContent = S.paused ? 'paused' : 'diff in ' + pad(S.countdown) + 's';
  }

  async function start() {
    readHash();
    document.documentElement.dataset.tmTheme = S.theme;
    for (const sel of document.querySelectorAll('select.tm-select')) TMSelect.enhance(sel);
    bindSeg('#theme', S.theme, setTheme);
    bindSeg('#bucket', S.bucket, (v) => { S.bucket = parseInt(v, 10); S.bucketPinned = true; guarded(snapshot); });
    $('#run').addEventListener('change', (e) => { S.run = e.target.value; S.target = null; S.timeZoom.clear(); guarded(loadAll); });
    $('#baseline').addEventListener('change', (e) => { S.baseline = e.target.value; guarded(snapshot); });
    $('#target').addEventListener('change', (e) => { S.target = e.target.value; S.timeZoom.clear(); guarded(snapshot); });
    $('#pause').addEventListener('click', (e) => {
      S.paused = !S.paused;
      e.currentTarget.setAttribute('aria-pressed', String(S.paused));
      tick();
    });
    $('#refresh').addEventListener('click', () => { S.countdown = DIFF_EVERY_SEC; guarded(diff); });
    $('#reset-view').addEventListener('click', resetView);
    const dlg = $('#zoom');
    $('#zoom-close').addEventListener('click', closeZoom);
    dlg.addEventListener('close', closeZoom); // Esc
    dlg.addEventListener('click', (e) => { if (e.target === dlg) closeZoom(); }); // backdrop
    TM.register();
    await guarded(loadAll);
    setInterval(tick, 1000);
  }

  document.addEventListener('DOMContentLoaded', start);
})();
