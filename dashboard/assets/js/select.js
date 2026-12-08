/* The Mechanics select: a scripted listbox that replaces the browser's native
   option popup (which ignores theme tokens and draws OS-blue highlights).
   The native <select> stays in the DOM, hidden, as the single source of truth:
   app code keeps using `select.value`, option lists and `change` events.

   Item grammar: selection = fill (--tm-select-bg), hover = tint, keyboard
   focus = ink frame on the item, menu = 2px ink frame + hard offset shadow. */
(function (global) {
  'use strict';
  let uid = 0;

  function enhance(select) {
    if (select.__tm) return select.__tm;
    const id = 'tm-dd-' + (++uid);
    const root = document.createElement('span');
    root.className = 'tm-dd';
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'tm-dd__btn';
    btn.setAttribute('role', 'combobox');
    btn.setAttribute('aria-haspopup', 'listbox');
    btn.setAttribute('aria-expanded', 'false');
    btn.setAttribute('aria-controls', id);
    const labelledBy = select.getAttribute('aria-labelledby');
    if (labelledBy) btn.setAttribute('aria-labelledby', labelledBy + ' ' + id + '-v');
    const label = document.createElement('span');
    label.className = 'tm-dd__label';
    label.id = id + '-v';
    const caret = document.createElement('span');
    caret.className = 'tm-caret';
    caret.setAttribute('aria-hidden', 'true');
    btn.append(label, caret);
    const menu = document.createElement('ul');
    menu.className = 'tm-dd__menu';
    menu.id = id;
    menu.setAttribute('role', 'listbox');
    menu.tabIndex = -1;
    menu.hidden = true;

    select.parentNode.insertBefore(root, select);
    root.append(select, btn, menu);
    select.classList.add('tm-dd__native');
    select.tabIndex = -1;
    select.setAttribute('aria-hidden', 'true');

    let active = -1;
    const items = () => Array.from(menu.children);

    function sync() {
      const opts = Array.from(select.options);
      const cur = opts[select.selectedIndex];
      label.textContent = cur ? cur.textContent : '—';
      btn.title = label.textContent;
      btn.disabled = opts.length === 0;
      menu.replaceChildren(...opts.map((o, i) => {
        const li = document.createElement('li');
        li.className = 'tm-dd__opt';
        li.id = id + '-o' + i;
        li.setAttribute('role', 'option');
        li.setAttribute('aria-selected', String(i === select.selectedIndex));
        li.textContent = o.textContent;
        li.addEventListener('pointerenter', () => setActive(i, false));
        li.addEventListener('click', () => choose(i));
        return li;
      }));
    }

    function setActive(i, keyboard) {
      const list = items();
      if (!list.length) return;
      active = Math.max(0, Math.min(list.length - 1, i));
      list.forEach((li, k) => {
        li.toggleAttribute('data-active', k === active);
        li.toggleAttribute('data-kbd', keyboard && k === active);
      });
      menu.setAttribute('aria-activedescendant', list[active].id);
      if (keyboard) list[active].scrollIntoView({ block: 'nearest' });
    }

    function open() {
      if (btn.disabled || !menu.hidden) return;
      sync();
      menu.hidden = false;
      root.toggleAttribute('data-open', true);
      btn.setAttribute('aria-expanded', 'true');
      setActive(Math.max(0, select.selectedIndex), true);
      menu.focus({ preventScroll: true });
      document.addEventListener('pointerdown', outside, true);
    }

    function close(refocus) {
      if (menu.hidden) return;
      menu.hidden = true;
      root.removeAttribute('data-open');
      btn.setAttribute('aria-expanded', 'false');
      document.removeEventListener('pointerdown', outside, true);
      if (refocus) btn.focus();
    }

    function outside(e) {
      if (!root.contains(e.target)) close(false);
    }

    function choose(i) {
      const changed = i !== select.selectedIndex;
      select.selectedIndex = i;
      close(true);
      sync();
      if (changed) select.dispatchEvent(new Event('change', { bubbles: true }));
    }

    btn.addEventListener('click', () => (menu.hidden ? open() : close(true)));
    btn.addEventListener('keydown', (e) => {
      if (['ArrowDown', 'ArrowUp', 'Enter', ' '].includes(e.key)) {
        e.preventDefault();
        open();
      }
    });
    menu.addEventListener('keydown', (e) => {
      const n = items().length;
      switch (e.key) {
        case 'ArrowDown': setActive(active + 1, true); break;
        case 'ArrowUp': setActive(active - 1, true); break;
        case 'Home': setActive(0, true); break;
        case 'End': setActive(n - 1, true); break;
        case 'PageDown': setActive(active + 8, true); break;
        case 'PageUp': setActive(active - 8, true); break;
        case 'Enter': case ' ': choose(active); break;
        case 'Escape': close(true); break;
        case 'Tab': close(false); return;
        default: {
          // type-ahead: jump to the next option starting with the typed character
          if (e.key.length !== 1) return;
          const ch = e.key.toLowerCase();
          const list = items();
          for (let k = 1; k <= n; k++) {
            const j = (active + k) % n;
            if (list[j].textContent.trim().toLowerCase().startsWith(ch)) { setActive(j, true); break; }
          }
        }
      }
      e.preventDefault();
    });

    // Keep in sync when app code replaces options or sets `.value`.
    new MutationObserver(sync).observe(select, { childList: true, subtree: true, characterData: true });
    select.addEventListener('change', sync);
    sync();
    select.__tm = { sync, open, close, root };
    return select.__tm;
  }

  global.TMSelect = {
    enhance,
    /** Re-read `.value` after programmatic changes (setting `.value` fires no event). */
    sync(select) { if (select.__tm) select.__tm.sync(); },
  };
})(window);
