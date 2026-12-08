/* ECharts theme adapter for The Mechanics (Light / Dark / Coffee).
   Structure adapted from the homestack `aiusage-echarts-theme.js` adapter:
   every color is read at runtime from the --tm-* CSS custom properties, so a
   theme switch only re-registers the theme and calls setTheme on live charts. */
(function (global) {
  'use strict';
  const THEME = 'tm';
  const live = new Set();

  const css = (name) => getComputedStyle(document.documentElement).getPropertyValue(name).trim();
  const palette = () => [1, 2, 3, 4, 5, 6, 7, 8].map((i) => css('--tm-chart-' + i));

  function build() {
    const text = css('--tm-text'), text2 = css('--tm-text-2'), text3 = css('--tm-text-3');
    const grid = css('--tm-chart-grid'), axis = css('--tm-chart-axis'), ink = css('--tm-ink');
    const mono = css('--tm-font-mono'), ui = css('--tm-font-ui');
    const axisCommon = {
      axisLine: { show: true, lineStyle: { color: ink, width: 1 } },
      axisTick: { show: false },
      axisLabel: { color: text2, fontFamily: mono, fontSize: 11, fontWeight: 500, hideOverlap: true },
      nameTextStyle: { color: text3, fontFamily: mono, fontSize: 11 },
      splitLine: { show: true, lineStyle: { color: grid, width: 1 } },
      splitArea: { show: false },
    };
    return {
      color: palette(),
      backgroundColor: 'transparent',
      textStyle: { color: text, fontFamily: ui },
      grid: { left: 52, right: 56, top: 50, bottom: 26, containLabel: false },
      categoryAxis: { ...axisCommon, splitLine: { show: false } },
      timeAxis: axisCommon,
      valueAxis: { ...axisCommon, axisLine: { show: false } },
      logAxis: { ...axisCommon, axisLine: { show: false } },
      legend: {
        type: 'scroll', top: 2, left: 8, right: 8, itemWidth: 14, itemHeight: 8, itemGap: 10,
        textStyle: { color: text2, fontFamily: mono, fontSize: 11 },
        pageTextStyle: { color: text2, fontFamily: mono },
        inactiveColor: css('--tm-text-disabled'),
      },
      tooltip: {
        backgroundColor: css('--tm-surface'), borderColor: ink, borderWidth: 2,
        textStyle: { color: text, fontFamily: mono, fontSize: 11 },
        extraCssText: 'border-radius:3px;box-shadow:' + css('--tm-shadow-overlay') + ';',
        axisPointer: { lineStyle: { color: axis, type: 'dashed' }, crossStyle: { color: axis } },
      },
      line: { symbol: 'none', showSymbol: false, lineStyle: { width: 1.6 }, emphasis: { disabled: true } },
      bar: { barMaxWidth: 18, barCategoryGap: '30%', emphasis: { disabled: true } },
      dataZoom: { textStyle: { color: text2 }, borderColor: grid },
      markLine: { symbol: 'none', silent: false },
    };
  }

  function register() {
    global.echarts.registerTheme(THEME, build());
  }

  function init(el) {
    register();
    const chart = global.echarts.init(el, THEME, { renderer: 'svg' });
    live.add(chart);
    const ro = new ResizeObserver(() => chart.resize());
    ro.observe(el);
    chart.__ro = ro;
    return chart;
  }

  function dispose(chart) {
    live.delete(chart);
    if (chart.__ro) chart.__ro.disconnect();
    chart.dispose();
  }

  /** Re-read CSS tokens after a theme switch and apply to every live chart. */
  function refresh() {
    register();
    for (const c of live) {
      if (typeof c.setTheme === 'function') c.setTheme(THEME);
    }
  }

  const tone = (t) => ({
    threshold: { color: css('--tm-chart-threshold'), type: 'dashed' },
    target: { color: css('--tm-chart-target'), type: 'dotted' },
    event: { color: css('--tm-text-3'), type: 'solid' },
    neutral: { color: css('--tm-chart-axis'), type: 'dashed' },
  })[t] || { color: css('--tm-chart-axis'), type: 'dashed' };

  global.TM = { THEME, build, register, init, dispose, refresh, css, palette, tone };
})(window);
