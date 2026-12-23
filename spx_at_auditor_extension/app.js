const STORAGE_KEY = 'spx_at_auditor_v1';

// DOM refs
const hubTag = document.getElementById('hubTag');
const savedTag = document.getElementById('savedTag');
const btnRefreshATs = document.getElementById('btnRefreshATs');
const btnClearAll = document.getElementById('btnClearAll');
const atSearchTypeEl = document.getElementById('atSearchType');
const atPoolPagesEl = document.getElementById('atPoolPages');
const clusterFilterTxt = document.getElementById('clusterFilterTxt');
const clusterChipsEl = document.getElementById('clusterChips');
const btnAllClusters = document.getElementById('btnAllClusters');
const atIdInput = document.getElementById('atIdInput');
const btnFetchPastedATs = document.getElementById('btnFetchPastedATs');
const chkCheckHistory = document.getElementById('chkCheckHistory');

const atAvailCount = document.getElementById('atAvailCount');
const atSelCount = document.getElementById('atSelCount');
const atStatusFilter = document.getElementById('atStatusFilter');
const btnSelectVisibleATs = document.getElementById('btnSelectVisibleATs');
const btnUnselectAllATs = document.getElementById('btnUnselectAllATs');
const chkMasterAT = document.getElementById('chkMasterAT');
const atPickerBody = document.getElementById('atPickerBody');
const btnAuditRun = document.getElementById('btnAuditRun');
const btnStop = document.getElementById('btnStop');
const chkOnlyOpenDest = document.getElementById('chkOnlyOpenDest');

const progWrap = document.getElementById('progWrap');
const progBar = document.getElementById('progBar');
const statusLine = document.getElementById('statusLine');

const kpiAudit = document.getElementById('kpiAudit');
const kpiAtPool = document.getElementById('kpiAtPool');
const kpiCrit = document.getElementById('kpiCrit');
const kpiCritSub = document.getElementById('kpiCritSub');
const kpiWarn = document.getElementById('kpiWarn');
const kpiReloc = document.getElementById('kpiReloc');
const kpiNoDest = document.getElementById('kpiNoDest');
const kpiWorst = document.getElementById('kpiWorst');
const kpiWorstSub = document.getElementById('kpiWorstSub');
const cntReloc = document.getElementById('cntReloc');
const cntAll = document.getElementById('cntAll');

const relocSearch = document.getElementById('relocSearch');
const relocLevelFilter = document.getElementById('relocLevelFilter');
const btnExportRelocCsv = document.getElementById('btnExportRelocCsv');
const btnCopyReloc = document.getElementById('btnCopyReloc');
const relocBody = document.getElementById('relocBody');

const atSummaryBody = document.getElementById('atSummaryBody');
const guideGroupMode = document.getElementById('guideGroupMode');
const guideGrid = document.getElementById('guideGrid');
const btnCopyGuide = document.getElementById('btnCopyGuide');

const allSearch = document.getElementById('allSearch');
const allStatusFilter = document.getElementById('allStatusFilter');
const btnExportAllCsv = document.getElementById('btnExportAllCsv');
const allBody = document.getElementById('allBody');

// Map DOM
const mapStage = document.getElementById('mapStage');
const mapCanvas = document.getElementById('mapCanvas');
const mapTooltip = document.getElementById('mapTooltip');
const mapSide = document.getElementById('mapSide');
const mapStyleEl = document.getElementById('mapStyle');
const chkMapPolys = document.getElementById('chkMapPolys');
const chkMapVectors = document.getElementById('chkMapVectors');
const chkMapOnlyFlagged = document.getElementById('chkMapOnlyFlagged');
const btnZoomIn = document.getElementById('btnZoomIn');
const btnZoomOut = document.getElementById('btnZoomOut');
const btnMapFit = document.getElementById('btnMapFit');
const btnMapPng = document.getElementById('btnMapPng');

// App state
let currentHubInfo = { stationId: 0, name: '', lat: 0, lng: 0 };
let hubClusters = []; // GeoJSON cluster polygons
let hubZoneNames = [];
let statusMap = null;
let orderMap = null;

let loadedATs = []; // ATs pool indexed from Hub / pasted
let selectedAtIds = new Set();
let selectedClusterFilters = new Set();
let auditResults = []; // Array of audited BR rows
let auditedAtMeta = {}; // atId -> AT summary metadata
let selectedDestOverride = {}; // br -> chosen destAtId
let selectedMapBr = '';
let stopped = false;

// Caches
const stationClusterCache = {};
const cepCache = {};
const geoCodeCache = {};
let sensitiveBlockedCount = 0;

const AT_STATUS_MAP = {
  0: 'Created',
  1: 'Processing',
  2: 'Processed',
  3: 'Assigned',
  4: 'Partially Assigned',
  5: 'Complete',
  7: 'Canceled',
  8: 'Onhold',
  9: 'Pre Allocate'
};
const OPEN_AT_STATUSES = new Set([0, 1, 2, 3, 4, 8, 9]);
const PROCESSING_AT_STATUSES = new Set([0, 1, 2, 4, 9]);

function normStr(s) {
  return String(s || '')
    .normalize('NFD')
    .replace(/[\u0300-\u036f]/g, '')
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, ' ')
    .trim();
}

function escHtml(s) {
  return String(s == null ? '' : s)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function fmtNum(val, dec = 1) {
  const n = Number(val);
  if (!Number.isFinite(n)) return '-';
  return n.toLocaleString('pt-BR', { minimumFractionDigits: dec, maximumFractionDigits: dec });
}

function formatCep(raw) {
  if (!raw) return '';
  const d = String(raw).replace(/\D/g, '');
  if (d.length !== 8 || /^0+$/.test(d)) return '';
  return `${d.slice(0, 5)}-${d.slice(5)}`;
}

function atStatusName(code) {
  return AT_STATUS_MAP[code] || `Status ${code}`;
}

function haversineKm(lat1, lng1, lat2, lng2) {
  if (!lat1 || !lng1 || !lat2 || !lng2) return 0;
  const R = 6371;
  const toRad = d => (d * Math.PI) / 180;
  const dLat = toRad(lat2 - lat1);
  const dLng = toRad(lng2 - lng1);
  const a = Math.sin(dLat / 2) ** 2 + Math.cos(toRad(lat1)) * Math.cos(toRad(lat2)) * Math.sin(dLng / 2) ** 2;
  return 2 * R * Math.asin(Math.sqrt(a));
}

function getPolygonCentroid(geo) {
  if (!geo || !geo.coordinates) return null;
  let ring = null;
  if (geo.type === 'Polygon' && geo.coordinates.length) ring = geo.coordinates[0];
  else if (geo.type === 'MultiPolygon' && geo.coordinates.length && geo.coordinates[0].length) ring = geo.coordinates[0][0];
  if (!ring || !ring.length) return null;
  let sLng = 0, sLat = 0;
  for (const pt of ring) { sLng += pt[0]; sLat += pt[1]; }
  return { lat: sLat / ring.length, lng: sLng / ring.length };
}

function pointInRing(lng, lat, ring) {
  let inside = false;
  for (let i = 0, j = ring.length - 1; i < ring.length; j = i++) {
    const xi = ring[i][0], yi = ring[i][1];
    const xj = ring[j][0], yj = ring[j][1];
    const intersect = ((yi > lat) !== (yj > lat)) && (lng < ((xj - xi) * (lat - yi)) / ((yj - yi) || 1e-12) + xi);
    if (intersect) inside = !inside;
  }
  return inside;
}

function matchClusterByGeo(lat, lng, clusters) {
  if (!lat || !lng || !clusters || !clusters.length) return '';
  for (const c of clusters) {
    const geo = c.cluster_geo_info;
    if (!geo || !geo.coordinates) continue;
    if (geo.type === 'Polygon' && geo.coordinates.length) {
      if (pointInRing(lng, lat, geo.coordinates[0])) return c.cluster_name || '';
    } else if (geo.type === 'MultiPolygon') {
      for (const poly of geo.coordinates) {
        if (poly && poly.length && pointInRing(lng, lat, poly[0])) return c.cluster_name || '';
      }
    }
  }
  return '';
}

function pointToSegmentKm(lat, lng, lat1, lng1, lat2, lng2) {
  const cosLat = Math.cos((lat * Math.PI) / 180);
  const px = lng * cosLat, py = lat;
  const ax = lng1 * cosLat, ay = lat1;
  const bx = lng2 * cosLat, by = lat2;
  const dx = bx - ax, dy = by - ay;
  const len2 = dx * dx + dy * dy;
  let t = len2 > 0 ? ((px - ax) * dx + (py - ay) * dy) / len2 : 0;
  t = Math.max(0, Math.min(1, t));
  const cx = lng1 + t * (lng2 - lng1);
  const cy = lat1 + t * (lat2 - lat1);
  return haversineKm(lat, lng, cy, cx);
}

function distanceToClusterKm(lat, lng, clusterName) {
  if (!lat || !lng || !clusterName || !hubClusters.length) return 0;
  const c = hubClusters.find(x => x.cluster_name === clusterName);
  if (!c || !c.cluster_geo_info || !c.cluster_geo_info.coordinates) return 0;
  const geo = c.cluster_geo_info;
  const rings = geo.type === 'Polygon'
    ? [geo.coordinates[0]]
    : (geo.type === 'MultiPolygon' ? geo.coordinates.map(p => p[0]) : []);
  for (const ring of rings) {
    if (ring && ring.length && pointInRing(lng, lat, ring)) return 0;
  }
  let minKm = Infinity;
  for (const ring of rings) {
    if (!ring || ring.length < 2) continue;
    for (let i = 0; i < ring.length - 1; i++) {
      const d = pointToSegmentKm(lat, lng, ring[i][1], ring[i][0], ring[i + 1][1], ring[i + 1][0]);
      if (d < minKm) minKm = d;
    }
  }
  return Number.isFinite(minKm) ? minKm : 0;
}

// --- Persistência ---
let saveTimer = null;
function scheduleSave() {
  if (saveTimer) clearTimeout(saveTimer);
  saveTimer = setTimeout(() => {
    const payload = {
      atIdInput: atIdInput.value,
      loadedATs: loadedATs.slice(0, 400),
      selectedAtIds: Array.from(selectedAtIds),
      selectedClusterFilters: Array.from(selectedClusterFilters),
      auditResults,
      auditedAtMeta,
      selectedDestOverride,
      cepCacheSnapshot: Object.fromEntries(Object.entries(cepCache).filter(([, v]) => v && typeof v === 'object' && !v.then)),
      geoCacheSnapshot: Object.fromEntries(Object.entries(geoCodeCache).filter(([, v]) => v && typeof v === 'object' && !v.then)),
      savedAt: new Date().toLocaleTimeString('pt-BR')
    };
    chrome.storage.local.set({ [STORAGE_KEY]: payload }, () => {
      savedTag.textContent = `Salvo (${payload.savedAt})`;
    });
  }, 300);
}

function loadSavedState() {
  chrome.storage.local.get([STORAGE_KEY], data => {
    const st = data && data[STORAGE_KEY];
    if (st) {
      if (st.atIdInput) atIdInput.value = st.atIdInput;
      if (Array.isArray(st.loadedATs)) loadedATs = st.loadedATs;
      if (Array.isArray(st.selectedAtIds)) selectedAtIds = new Set(st.selectedAtIds);
      if (Array.isArray(st.selectedClusterFilters)) selectedClusterFilters = new Set(st.selectedClusterFilters);
      if (Array.isArray(st.auditResults)) auditResults = st.auditResults;
      if (st.auditedAtMeta) auditedAtMeta = st.auditedAtMeta;
      if (st.selectedDestOverride) selectedDestOverride = st.selectedDestOverride;
      if (st.cepCacheSnapshot) Object.assign(cepCache, st.cepCacheSnapshot);
      if (st.geoCacheSnapshot) Object.assign(geoCodeCache, st.geoCacheSnapshot);
      if (st.savedAt) savedTag.textContent = `Restaurado (${st.savedAt})`;
    }
    renderClusterChips();
    renderAtPicker();
    renderAllViews();
    initHubContext();
  });
}

// --- Tabs ---
function switchTab(tabName) {
  document.querySelectorAll('.tab-btn').forEach(b => b.classList.toggle('active', b.dataset.tab === tabName));
  document.querySelectorAll('.tab-pane').forEach(p => p.classList.toggle('active', p.id === `pane-${tabName}`));
  if (tabName === 'map') {
    setTimeout(() => {
      resizeMapCanvas();
      if (!mapState.initialized) fitMapToAudit();
      else requestMapDraw();
    }, 30);
  }
}
document.querySelectorAll('.tab-btn').forEach(b => b.addEventListener('click', () => switchTab(b.dataset.tab)));

// --- APIs SPX ---
async function getCsrfToken() {
  const cookies = await chrome.cookies.getAll({ url: 'https://spx.shopee.com.br/' });
  const c = cookies.find(x => x.name === 'csrftoken' || x.name === 'CSRF_TOKEN');
  return c ? decodeURIComponent(c.value) : '';
}

async function apiGet(path, csrf) {
  const res = await fetch(`https://spx.shopee.com.br${path}`, {
    method: 'GET',
    credentials: 'include',
    headers: { 'accept': 'application/json,text/plain,*/*', 'app': 'FMS Portal', 'x-csrftoken': csrf }
  });
  if (!res.ok) throw new Error(`HTTP ${res.status}`);
  const json = await res.json();
  if (json.retcode !== 0) throw new Error(json.message || `Erro ${json.retcode}`);
  return json.data || {};
}

async function apiPost(path, body, csrf) {
  const res = await fetch(`https://spx.shopee.com.br${path}`, {
    method: 'POST',
    credentials: 'include',
    headers: { 'accept': 'application/json,text/plain,*/*', 'content-type': 'application/json;charset=UTF-8', 'app': 'FMS Portal', 'x-csrftoken': csrf },
    body: JSON.stringify(body)
  });
  if (!res.ok) throw new Error(`HTTP ${res.status}`);
  const json = await res.json();
  if (json.retcode !== 0) throw new Error(json.message || `Erro ${json.retcode}`);
  return json.data || {};
}

async function initHubContext() {
  try {
    const csrf = await getCsrfToken();
    const st = await apiGet('/api/admin/basicserver/current_user/current_station_info', csrf);
    const stId = st.current_station_id || 0;
    const stName = st.current_station_name || '';
    if (!stId) {
      hubTag.textContent = 'Hub: abra uma aba SPX logada';
      return;
    }
    const [det, clus, zones] = await Promise.all([
      apiGet(`/api/admin/networkroute/site_management/station/details?station_id=${stId}`, csrf).catch(() => ({})),
      apiGet(`/api/spx/smartsorting/zone/lm_cluster/station_cluster?station_id=${stId}`, csrf).then(d => d.cluster_list || []).catch(() => []),
      apiGet(`/api/spx/lmroute/adminapi/cluster/zone_name/list?count=200&zone_status=0&station_id=${stId}`, csrf).then(d => (d.list || []).map(x => x.zone_name).filter(Boolean)).catch(() => [])
    ]);
    currentHubInfo = {
      stationId: stId,
      name: det.station_name || stName || `Station ${stId}`,
      lat: Number(det.latitude || 0),
      lng: Number(det.longitude || 0)
    };
    hubClusters = clus;
    hubZoneNames = Array.from(new Set([].concat(zones).concat(clus.map(c => c.cluster_name).filter(Boolean)))).sort();
    hubTag.textContent = `Hub: ${currentHubInfo.name} (${hubClusters.length} polígonos)`;
    renderClusterChips();
    renderAllViews();
  } catch (_) {
    hubTag.textContent = 'Hub: conecte na SPX';
  }
}

async function ensureStatusMaps(csrf) {
  if (statusMap && orderMap) return;
  statusMap = {};
  orderMap = {};
  try {
    const d = await apiGet('/api/track/admin/config/list', csrf);
    const ts = d.tracking_status || d.tracking_status_list || {};
    Object.keys(ts).forEach(k => { statusMap[ts[k]] = k; });
    const os = d.order_tracking_status || {};
    Object.keys(os).forEach(k => { orderMap[os[k]] = k; });
  } catch (_) {}
}

// --- Carregamento de ATs ---
function normalizeAtRecord(at) {
  const brs = String(at.shipment_id || '')
    .split(/[\s,;]+/)
    .map(s => s.trim().toUpperCase())
    .filter(s => s.startsWith('BR') || s.length >= 10);
  return {
    assignment_task_id: at.assignment_task_id,
    status: Number(at.status),
    statusName: atStatusName(Number(at.status)),
    cluster: at.cluster || '',
    city: at.city || '',
    neighborhood: at.neighborhood || '',
    corridor_cage: at.corridor_cage || '-',
    driver_name: at.driver_name || '-',
    agency: at.agency || '-',
    vehicle_name: at.planned_vehicle_type || at.vehicle_name || '-',
    order_count: Number(at.order_count || brs.length || 0),
    ctime: Number(at.ctime || 0),
    brs: Array.from(new Set(brs))
  };
}

function mergeATs(newList) {
  const map = {};
  loadedATs.forEach(a => { map[a.assignment_task_id] = a; });
  newList.forEach(a => { if (a.assignment_task_id) map[a.assignment_task_id] = a; });
  loadedATs = Object.values(map).sort((a, b) => b.ctime - a.ctime);
}

async function loadHubATs() {
  btnRefreshATs.disabled = true;
  statusLine.textContent = 'Carregando ATs do Hub...';
  try {
    const csrf = await getCsrfToken();
    const pages = Number(atPoolPagesEl.value) || 4;
    const searchType = Number(atSearchTypeEl.value) || 0;
    const baseBody = { count: 50, search_type: searchType };
    if (selectedClusterFilters.size > 0) {
      baseBody.cluster_list_str = Array.from(selectedClusterFilters).join(',');
    }

    const fetched = [];
    for (let p = 1; p <= pages; p++) {
      statusLine.textContent = `Buscando página ${p} de ${pages} de ATs...`;
      const d = await apiPost('/spx_delivery/admin/assignment/assignment_task/search/v2', { ...baseBody, pageno: p }, csrf);
      const lst = d.list || [];
      lst.forEach(raw => fetched.push(normalizeAtRecord(raw)));
      if (lst.length < 50) break;
    }

    // Se havia filtro de cluster, carrega também um pool geral (2 págs) para termos ATs destino de outros clusters!
    if (selectedClusterFilters.size > 0) {
      statusLine.textContent = 'Indexando ATs de outros clusters para destino de realocação...';
      for (let p = 1; p <= 3; p++) {
        const d2 = await apiPost('/spx_delivery/admin/assignment/assignment_task/search/v2', { pageno: p, count: 50, search_type: 0 }, csrf);
        const lst2 = d2.list || [];
        lst2.forEach(raw => fetched.push(normalizeAtRecord(raw)));
        if (lst2.length < 50) break;
      }
    }

    loadedATs = [];
    mergeATs(fetched);
    renderClusterChips();
    renderAtPicker();
    renderAllViews();
    scheduleSave();
    statusLine.textContent = `${loadedATs.length} ATs carregadas. Marque as ATs que deseja auditar e clique em "Conferir Fora de Rota".`;
  } catch (e) {
    statusLine.textContent = `Erro ao carregar ATs: ${e.message} (mantenha a SPX aberta e logada).`;
  } finally {
    btnRefreshATs.disabled = false;
  }
}

btnFetchPastedATs.addEventListener('click', async () => {
  const ids = Array.from(new Set(
    atIdInput.value.split(/[\s,;]+/).map(s => s.trim().toUpperCase()).filter(s => s.startsWith('AT'))
  ));
  if (!ids.length) {
    statusLine.textContent = 'Nenhum código AT válido (ex: AT20261209ELU0T) encontrado.';
    return;
  }
  btnFetchPastedATs.disabled = true;
  statusLine.textContent = `Buscando ${ids.length} AT(s) colada(s)...`;
  try {
    const csrf = await getCsrfToken();
    const fetched = [];
    for (let i = 0; i < ids.length; i++) {
      const id = ids[i];
      statusLine.textContent = `Buscando AT ${i + 1}/${ids.length}: ${id}...`;
      try {
        const d = await apiPost('/spx_delivery/admin/assignment/assignment_task/search/v2', {
          assignment_task_id: id, pageno: 1, count: 10, search_type: 0
        }, csrf);
        (d.list || []).forEach(raw => {
          const rec = normalizeAtRecord(raw);
          fetched.push(rec);
          selectedAtIds.add(rec.assignment_task_id);
        });
      } catch (_) {}
    }
    // Também garante índice de ATs abertas para realocação caso o pool esteja vazio
    if (loadedATs.length < 50) {
      for (let p = 1; p <= 3; p++) {
        try {
          const d2 = await apiPost('/spx_delivery/admin/assignment/assignment_task/search/v2', { pageno: p, count: 50, search_type: 0 }, csrf);
          const l2 = d2.list || [];
          l2.forEach(raw => fetched.push(normalizeAtRecord(raw)));
          if (l2.length < 50) break;
        } catch (_) {}
      }
    }
    mergeATs(fetched);
    renderClusterChips();
    renderAtPicker();
    scheduleSave();
    statusLine.textContent = `${fetched.length} ATs carregadas e marcadas para conferência.`;
  } catch (e) {
    statusLine.textContent = `Erro ao buscar ATs: ${e.message}`;
  } finally {
    btnFetchPastedATs.disabled = false;
  }
});

// --- Chips & Tabela Seletora de ATs ---
function renderClusterChips() {
  const fromATs = loadedATs.map(a => a.cluster).filter(Boolean);
  const allNames = Array.from(new Set([].concat(hubZoneNames).concat(fromATs))).sort();
  const q = clusterFilterTxt.value.trim().toLowerCase();
  const visible = q ? allNames.filter(n => n.toLowerCase().includes(q)) : allNames;

  if (!visible.length) {
    clusterChipsEl.innerHTML = '<span style="font-size:11.5px;color:#64748b;">Nenhum cluster encontrado. Clique em "Carregar ATs do Hub".</span>';
    return;
  }
  clusterChipsEl.innerHTML = visible.map(name => {
    const on = selectedClusterFilters.has(name);
    const cnt = loadedATs.filter(a => a.cluster === name && OPEN_AT_STATUSES.has(a.status)).length;
    return `<span class="chip ${on ? 'on' : ''}" data-cl="${escHtml(name)}">${escHtml(name)}${cnt ? ` (${cnt})` : ''}</span>`;
  }).join('');

  clusterChipsEl.querySelectorAll('.chip').forEach(el => {
    el.addEventListener('click', () => {
      const cl = el.dataset.cl;
      if (selectedClusterFilters.has(cl)) selectedClusterFilters.delete(cl);
      else selectedClusterFilters.add(cl);
      renderClusterChips();
      renderAtPicker();
      scheduleSave();
    });
  });
}

function getVisiblePickerATs() {
  const stFilter = atStatusFilter.value;
  return loadedATs.filter(a => {
    if (selectedClusterFilters.size > 0 && !selectedClusterFilters.has(a.cluster)) return false;
    if (stFilter === 'OPEN' && !OPEN_AT_STATUSES.has(a.status)) return false;
    if (stFilter === 'PROCESSING' && !PROCESSING_AT_STATUSES.has(a.status)) return false;
    if (stFilter === 'ASSIGNED' && a.status !== 3) return false;
    return true;
  });
}

function updateSelectedCounter() {
  atSelCount.textContent = selectedAtIds.size;
  btnAuditRun.disabled = selectedAtIds.size === 0;
}

function renderAtPicker() {
  const list = getVisiblePickerATs();
  atAvailCount.textContent = list.length;
  updateSelectedCounter();

  if (!list.length) {
    atPickerBody.innerHTML = '<tr><td colspan="8" class="empty-msg">Nenhuma AT para os filtros atuais.</td></tr>';
    return;
  }
  const frag = document.createDocumentFragment();
  list.slice(0, 250).forEach(a => {
    const tr = document.createElement('tr');
    const chk = selectedAtIds.has(a.assignment_task_id);
    const stCls = a.status === 5 ? 'pill-norm' : (a.status === 3 ? 'pill-blue' : 'pill-ok');
    tr.innerHTML = `
      <td><input type="checkbox" class="at-chk" data-atid="${escHtml(a.assignment_task_id)}" ${chk ? 'checked' : ''} /></td>
      <td><b>${escHtml(a.assignment_task_id)}</b></td>
      <td><span class="cage">${escHtml(a.corridor_cage || '-')}</span></td>
      <td><b>${escHtml(a.cluster || '(Sem Cluster)')}</b></td>
      <td>${escHtml([a.city, a.neighborhood].filter(Boolean).join(' / ') || '-')}</td>
      <td><span class="pill ${stCls}">${escHtml(a.statusName)}</span></td>
      <td class="num"><b>${a.brs.length || a.order_count}</b></td>
      <td style="font-size:11px;color:#475569;">${escHtml(a.driver_name)}</td>
    `;
    frag.appendChild(tr);
  });
  atPickerBody.innerHTML = '';
  atPickerBody.appendChild(frag);
  atPickerBody.querySelectorAll('.at-chk').forEach(cb => {
    cb.addEventListener('change', () => {
      const id = cb.dataset.atid;
      if (cb.checked) selectedAtIds.add(id);
      else selectedAtIds.delete(id);
      updateSelectedCounter();
      scheduleSave();
    });
  });
}

chkMasterAT.addEventListener('change', () => {
  const list = getVisiblePickerATs();
  if (chkMasterAT.checked) list.forEach(a => selectedAtIds.add(a.assignment_task_id));
  else list.forEach(a => selectedAtIds.delete(a.assignment_task_id));
  renderAtPicker();
  scheduleSave();
});

btnSelectVisibleATs.addEventListener('click', () => {
  getVisiblePickerATs().forEach(a => selectedAtIds.add(a.assignment_task_id));
  renderAtPicker();
  scheduleSave();
});

btnUnselectAllATs.addEventListener('click', () => {
  selectedAtIds.clear();
  chkMasterAT.checked = false;
  renderAtPicker();
  scheduleSave();
});

btnAllClusters.addEventListener('click', () => {
  selectedClusterFilters.clear();
  clusterFilterTxt.value = '';
  renderClusterChips();
  renderAtPicker();
  scheduleSave();
});

clusterFilterTxt.addEventListener('input', renderClusterChips);
atStatusFilter.addEventListener('change', renderAtPicker);
btnRefreshATs.addEventListener('click', loadHubATs);

// --- Geocodificação e Resolução de Endereço Real (CEP -> ViaCEP/BrasilAPI -> ArcGIS -> Polígono SPX) ---
async function lookupCepInfo(cepFormatted) {
  const digits = String(cepFormatted || '').replace(/\D/g, '');
  if (digits.length !== 8 || /^0+$/.test(digits)) return null;
  if (cepCache[digits] && !cepCache[digits].then) return cepCache[digits];
  if (cepCache[digits] && cepCache[digits].then) return cepCache[digits];

  const p = (async () => {
    let out = null;
    try {
      const r = await fetch(`https://viacep.com.br/ws/${digits}/json/`);
      if (r.ok) {
        const j = await r.json();
        if (j && !j.erro) {
          out = {
            cep: formatCep(digits),
            logradouro: j.logradouro || '',
            bairro: j.bairro || '',
            cidade: j.localidade || '',
            uf: j.uf || '',
            isGeneric: !j.logradouro && !j.bairro
          };
        }
      }
    } catch (_) {}
    if (!out) {
      try {
        const r2 = await fetch(`https://brasilapi.com.br/api/cep/v1/${digits}`);
        if (r2.ok) {
          const j2 = await r2.json();
          if (j2 && j2.city) {
            out = {
              cep: formatCep(digits),
              logradouro: j2.street || '',
              bairro: j2.neighborhood || '',
              cidade: j2.city || '',
              uf: j2.state || '',
              isGeneric: !j2.street && !j2.neighborhood
            };
          }
        }
      } catch (_) {}
    }
    if (out) cepCache[digits] = out;
    return out;
  })();

  cepCache[digits] = p;
  return p;
}

async function geocodeAddressArcGis(logradouro, bairro, cidade, uf) {
  if (!cidade) return null;
  const line = [logradouro, bairro, cidade, uf || 'CE', 'Brasil'].filter(Boolean).join(', ');
  const key = normStr(line);
  if (geoCodeCache[key] && !geoCodeCache[key].then) return geoCodeCache[key];
  if (geoCodeCache[key] && geoCodeCache[key].then) return geoCodeCache[key];

  const p = (async () => {
    try {
      const url = `https://geocode.arcgis.com/arcgis/rest/services/World/GeocodeServer/findAddressCandidates?SingleLine=${encodeURIComponent(line)}&maxLocations=1&f=json`;
      const r = await fetch(url);
      if (!r.ok) return null;
      const j = await r.json();
      const cand = j && Array.isArray(j.candidates) && j.candidates[0];
      if (!cand || !cand.location) return null;
      const res = {
        lat: Number(cand.location.y),
        lng: Number(cand.location.x),
        score: Number(cand.score || 0),
        level: logradouro ? 'street' : (bairro ? 'bairro' : 'city'),
        matchedAddr: cand.address || line
      };
      geoCodeCache[key] = res;
      return res;
    } catch (_) {
      return null;
    }
  })();

  geoCodeCache[key] = p;
  return p;
}

// --- Lotes SPX para os BRs das ATs ---
async function fetchBuyerCepMap(brs, csrf) {
  const map = {};
  const chunkSize = 50;
  for (let i = 0; i < brs.length && !stopped; i += chunkSize) {
    const chunk = brs.slice(i, i + chunkSize);
    try {
      const data = await apiPost('/api/fleet_order/awb/shipping_label/confirm', {
        shipment_ids: chunk, is_combine: 1
      }, csrf);
      [].concat(data.available_list || []).concat(data.unavailable_list || []).forEach(item => {
        const id = String(item.shipment_id || item.order_sn || item.source_input || '').toUpperCase();
        if (!id) return;
        const cep = formatCep(item.before_address_name) || (item.order_flow !== 2 ? formatCep(item.address_name) : '');
        if (cep) map[id] = cep;
      });
    } catch (_) {}
  }
  return map;
}

async function fetchCollectionPoolMap(brs, csrf) {
  const map = {};
  const chunkSize = 50;
  for (let i = 0; i < brs.length && !stopped; i += chunkSize) {
    const chunk = brs.slice(i, i + chunkSize);
    try {
      const data = await apiPost('/spx_delivery/admin/delivery/route/collection_pool/list/v2', {
        pageno: 1, count: chunk.length, shipment_id_list: chunk,
        min_length: -1, max_length: -1, min_width: -1, max_width: -1,
        min_height: -1, max_height: -1, min_weight: -1, max_weight: -1,
        min_any_dimension: -1, max_any_dimension: -1
      }, csrf);
      (data.list || []).forEach(item => {
        if (item.shipment_id) map[String(item.shipment_id).toUpperCase()] = item;
      });
    } catch (_) {}
  }
  return map;
}

// Dicionário vivo Bairro+Cidade -> Cluster aprendido com as próprias ATs carregadas do Hub
function buildHubKnowledgeDictionaries() {
  const bairroToCluster = {}; // norm("bairro|cidade") -> { cluster: count }
  const bairroOnlyToCluster = {}; // norm("bairro") -> { cluster: count }
  const cityToClusters = {}; // norm("cidade") -> { cluster: count }

  const addVote = (dict, key, cluster) => {
    if (!key || !cluster) return;
    if (!dict[key]) dict[key] = {};
    dict[key][cluster] = (dict[key][cluster] || 0) + 1;
  };

  loadedATs.forEach(at => {
    if (!at.cluster) return;
    const cNorm = normStr(at.city);
    const bNorm = normStr(at.neighborhood);
    if (cNorm) addVote(cityToClusters, cNorm, at.cluster);
    if (bNorm && cNorm) addVote(bairroToCluster, `${bNorm}|${cNorm}`, at.cluster);
    if (bNorm) addVote(bairroOnlyToCluster, bNorm, at.cluster);
  });

  // Reforça com dados já validados na auditoria (quando não foi crítico)
  auditResults.forEach(r => {
    if (r.riskLevel === 'CRIT') return;
    if (r.pinCluster && r.cepCidade && r.cepBairro) {
      addVote(bairroToCluster, `${normStr(r.cepBairro)}|${normStr(r.cepCidade)}`, r.pinCluster);
      addVote(cityToClusters, normStr(r.cepCidade), r.pinCluster);
    }
  });

  const pickTop = counts => {
    if (!counts) return null;
    const entries = Object.entries(counts).sort((a, b) => b[1] - a[1]);
    const total = entries.reduce((s, e) => s + e[1], 0);
    return { cluster: entries[0][0], share: entries[0][1] / total, total, all: counts };
  };

  return { bairroToCluster, bairroOnlyToCluster, cityToClusters, pickTop };
}

function inferCityFromClusterName(clusterName) {
  if (!clusterName) return '';
  const up = clusterName.toUpperCase();
  if (up.startsWith('FOR_')) return 'fortaleza';
  if (up.startsWith('MAR_')) return 'maracanau';
  if (up.startsWith('MRG_')) return 'maranguape';
  if (up.startsWith('CAS_')) return 'cascavel';
  if (up.startsWith('BEB_')) return 'beberibe';
  if (up.startsWith('HOR_')) return 'horizonte';
  if (up.startsWith('PCJ_')) return 'pacajus';
  if (up.startsWith('PCT_')) return 'pacatuba';
  if (up.startsWith('GUA_')) return 'guaiuba';
  if (up.startsWith('CHO_')) return 'chorozinho';
  if (up.startsWith('ITA_')) return 'itaitinga';
  if (up.startsWith('EUS_')) return 'eusebio';
  if (up.startsWith('AQR_')) return 'aquiraz';
  if (up.startsWith('CAU_')) return 'caucaia';
  return '';
}

function findBestTargetATs(targetCluster, cepCidade, cepBairro, originAtId) {
  const onlyOpen = chkOnlyOpenDest.checked;
  const candidates = loadedATs.filter(at => {
    if (at.assignment_task_id === originAtId) return false;
    if (onlyOpen && !OPEN_AT_STATUSES.has(at.status)) return false;
    if (!onlyOpen && at.status === 7) return false; // exclui Canceled
    return true;
  });

  const scored = [];
  const tClNorm = normStr(targetCluster);
  const cNorm = normStr(cepCidade);
  const bNorm = normStr(cepBairro);

  candidates.forEach(at => {
    let matchScore = 0;
    let matchType = '';
    if (targetCluster && at.cluster === targetCluster) {
      matchScore = 100;
      matchType = 'Cluster Exato';
    } else if (tClNorm && normStr(at.cluster) === tClNorm) {
      matchScore = 95;
      matchType = 'Cluster Exato';
    } else if (cNorm && bNorm && normStr(at.city) === cNorm && normStr(at.neighborhood) === bNorm) {
      matchScore = 70;
      matchType = 'Mesmo Bairro/Cidade';
    } else if (cNorm && normStr(at.city) === cNorm && (!targetCluster || targetCluster === '-')) {
      matchScore = 40;
      matchType = 'Mesma Cidade';
    }
    if (!matchScore) return;

    // Prioridade operacional: Em processamento/Processada > Partially > Assigned > Complete
    let statusBoost = 0;
    if (at.status === 1 || at.status === 2) statusBoost = 25;
    else if (at.status === 4 || at.status === 0 || at.status === 9) statusBoost = 18;
    else if (at.status === 3) statusBoost = 10;
    else if (at.status === 5) statusBoost = -40;

    scored.push({
      assignment_task_id: at.assignment_task_id,
      corridor_cage: at.corridor_cage,
      cluster: at.cluster,
      city: at.city,
      neighborhood: at.neighborhood,
      statusName: at.statusName,
      status: at.status,
      order_count: at.brs.length || at.order_count,
      driver_name: at.driver_name,
      matchType,
      rank: matchScore + statusBoost + (at.ctime / 1e12)
    });
  });

  scored.sort((a, b) => b.rank - a.rank);
  return scored.slice(0, 4);
}

async function auditOneBr(br, originAt, csrf, poolItem, awbCep, dicts) {
  const q = encodeURIComponent(br);
  const reqs = [
    apiGet(`/api/fleet_order/order/detail/order_info?shipment_id=${q}`, csrf),
    apiGet(`/api/fleet_order/order/detail/trade_info?shipment_id=${q}`, csrf).catch(() => ({}))
  ];
  if (chkCheckHistory.checked) {
    reqs.push(apiGet(`/api/fleet_order/order/detail/recipient_info?shipment_id=${q}&station_type=3`, csrf).catch(() => null));
  }
  const [inf, trd, rec] = await Promise.all(reqs);

  const bi = inf.basic_info || {};
  const buyer = trd.buyer_info || {};
  const pool = poolItem || {};
  const stCode = bi.status;
  const orderStatus = (stCode != null && (statusMap[stCode] || orderMap[stCode])) || (stCode != null ? `Status ${stCode}` : '-');

  const pinLat = Number(buyer.buyer_geo_lat || 0);
  const pinLng = Number(buyer.buyer_geo_lng || 0);
  const pinCluster = (pinLat && pinLng) ? matchClusterByGeo(pinLat, pinLng, hubClusters) : '';

  const cep = formatCep(awbCep) || formatCep(pool.zipcode) || formatCep(buyer.buyer_addr_zipcode) || '';
  const cepData = cep ? await lookupCepInfo(cep) : null;

  let cepLogradouro = (cepData && cepData.logradouro) || '';
  let cepBairro = (cepData && cepData.bairro) || pool.neighborhood || buyer.buyer_addr_district || buyer.buyer_addr_town || '';
  let cepCidade = (cepData && cepData.cidade) || buyer.buyer_addr_city || '';
  let cepUf = (cepData && cepData.uf) || 'CE';

  // Para CEPs únicos da cidade (sem bairro/rua no ViaCEP), consulta buyer_addr_district na SPX se necessário
  if ((!cepBairro || !cepCidade) && sensitiveBlockedCount < 8) {
    const allowed = (trd.sensitive_permission && trd.sensitive_permission.click_to_view_field_list) || [];
    const canView = f => !allowed.length || allowed.indexOf(f) >= 0;
    const toAsk = [];
    if (!cepBairro && canView('buyer_addr_district')) toAsk.push('buyer_addr_district');
    if (!cepCidade && canView('buyer_addr_city')) toAsk.push('buyer_addr_city');
    for (const fld of toAsk) {
      try {
        const d = await apiGet(`/api/fleet_order/order/detail/show_sensitive_data?shipment_id=${q}&data_field=${fld}`, csrf);
        if (d && d.data_detail) {
          sensitiveBlockedCount = 0;
          if (fld === 'buyer_addr_city') cepCidade = d.data_detail;
          else cepBairro = d.data_detail;
        }
      } catch (_) {
        sensitiveBlockedCount++;
        if (sensitiveBlockedCount >= 8) break;
      }
    }
  }

  // Geocodifica o endereço REAL (Rua/Bairro/Cidade do CEP) para encontrar a coordenada e polígono verdadeiros
  let realLat = 0, realLng = 0, realClusterByGeo = '', realGeoScore = 0;
  if (cepCidade && (cepLogradouro || cepBairro)) {
    const geo = await geocodeAddressArcGis(cepLogradouro, cepBairro, cepCidade, cepUf);
    if (geo && geo.score >= 80 && geo.lat && geo.lng) {
      realLat = geo.lat;
      realLng = geo.lng;
      realGeoScore = geo.score;
      realClusterByGeo = matchClusterByGeo(realLat, realLng, hubClusters);
    }
  }

  // Checa histórico de OnHold "Fora de Rota" + GPS real de tentativa anterior (se ativado)
  let hadOutOfRouteHistory = false;
  let opRealLat = 0, opRealLng = 0, opRealCluster = '';
  if (rec && rec.recipient && Array.isArray(rec.recipient.On_Hold)) {
    rec.recipient.On_Hold.forEach(oh => {
      const rsn = normStr(oh.on_hold_reason || '');
      if (rsn.includes('out of route') || rsn.includes('fora de rota') || rsn.includes('wrong route')) {
        hadOutOfRouteHistory = true;
      }
    });
  }
  if (rec && rec.recipient && rec.recipient.Delivered && rec.recipient.Delivered.geo_location) {
    const gl = rec.recipient.Delivered.geo_location;
    if (Number(gl.operation_lat) && Number(gl.operation_lng)) {
      opRealLat = Number(gl.operation_lat);
      opRealLng = Number(gl.operation_lng);
      opRealCluster = matchClusterByGeo(opRealLat, opRealLng, hubClusters);
    }
  }

  // Consenso do Bairro/Cidade no Hub
  const atCluster = originAt.cluster || '';
  const atCityNorm = normStr(originAt.city || inferCityFromClusterName(atCluster));
  const cepCityNorm = normStr(cepCidade);
  const cepBairroNorm = normStr(cepBairro);
  const domBairro = dicts.pickTop(dicts.bairroToCluster[`${cepBairroNorm}|${cepCityNorm}`]);

  const deviationKm = (pinLat && pinLng && realLat && realLng) ? haversineKm(pinLat, pinLng, realLat, realLng) : 0;

  // --- Motor de Score Fora de Rota (0 a 100+) ---
  let riskScore = 0;
  const reasons = [];

  // 1. Pin caiu fora do polígono da própria AT
  if (pinCluster && atCluster && pinCluster !== atCluster) {
    riskScore += 50;
    reasons.push(`Pin está no polígono ${pinCluster}, mas o BR está na AT de ${atCluster}`);
  }

  // 2. Cidade real do CEP diverge da Cidade da AT (cuidando de regiões de divisa como Fortaleza/Itaitinga)
  const atExpectedCity = inferCityFromClusterName(atCluster);
  const knownAtCities = new Set([atCityNorm, atExpectedCity].filter(Boolean));
  if (cepCityNorm && knownAtCities.size && !knownAtCities.has(cepCityNorm)) {
    // Exceção de divisa legítima se o próprio polígono real também bater no mesmo Cluster da AT
    if (!(realClusterByGeo && realClusterByGeo === atCluster)) {
      riskScore += 55;
      reasons.push(`Cidade do CEP (${cepCidade}) diverge da cidade da AT (${originAt.city || atExpectedCity})`);
    }
  }

  // 3. Endereço real do CEP (ViaCEP + ArcGIS) caiu em OUTRO Cluster
  if (realClusterByGeo && atCluster && realClusterByGeo !== atCluster) {
    if (deviationKm >= 1.2 || !knownAtCities.has(cepCityNorm)) {
      riskScore += 50;
      reasons.push(`CEP/Rua pertence ao cluster ${realClusterByGeo} (${fmtNum(deviationKm, 1)} km do Pin)`);
    } else {
      riskScore += 30;
      reasons.push(`Divisa: CEP aponta ${realClusterByGeo} (${fmtNum(deviationKm, 1)} km)`);
    }
  }

  // 4. Bairro do CEP tem histórico dominante forte (>70%) em outro Cluster
  if (domBairro && domBairro.total >= 2 && domBairro.share >= 0.7 && atCluster && domBairro.cluster !== atCluster) {
    if (!reasons.some(x => x.includes(domBairro.cluster))) {
      riskScore += 35;
      reasons.push(`Bairro ${cepBairro} pertence historicamente a ${domBairro.cluster} (${Math.round(domBairro.share * 100)}%)`);
    }
  }

  const distOutsidePinKm = (pinLat && pinLng && atCluster) ? distanceToClusterKm(pinLat, pinLng, atCluster) : 0;
  const distOutsideRealKm = (realLat && realLng && atCluster) ? distanceToClusterKm(realLat, realLng, atCluster) : 0;
  const maxOutsideClusterKm = Math.max(distOutsidePinKm, distOutsideRealKm);

  // 5. >10 km fora do polígono do Cluster da AT (ou >10 km de desvio Pin vs Endereço Real) -> Fora de Rota Crítico
  if (maxOutsideClusterKm > 10) {
    riskScore += 65;
    reasons.push(`Está a ${fmtNum(maxOutsideClusterKm, 1)} km (>10 km) fora do polígono do cluster ${atCluster}`);
  } else if (deviationKm > 10) {
    riskScore += 65;
    reasons.push(`Desvio de ${fmtNum(deviationKm, 1)} km (>10 km) entre o Pin e o endereço real do CEP`);
  } else if (deviationKm >= 3.5 && !reasons.length) {
    riskScore += 35;
    reasons.push(`Pin deslocado a ${fmtNum(deviationKm, 1)} km do endereço do CEP`);
  }

  // 6. Histórico prévio de Fora de Rota no pacote
  if (hadOutOfRouteHistory) {
    riskScore += 25;
    reasons.push('Já teve OnHold Fora de Rota anteriormente');
  }

  const riskLevel = riskScore >= 60 ? 'CRIT' : (riskScore >= 30 ? 'WARN' : 'OK');

  // Determina o Cluster Correto para Realocação
  let correctCluster = '';
  if (riskLevel !== 'OK') {
    correctCluster = opRealCluster || realClusterByGeo || (domBairro && domBairro.cluster) || (pinCluster && pinCluster !== atCluster ? pinCluster : '');
    if (!correctCluster && cepCityNorm) {
      const cDom = dicts.pickTop(dicts.cityToClusters[cepCityNorm]);
      if (cDom && cDom.cluster !== atCluster) correctCluster = cDom.cluster;
    }
  } else {
    correctCluster = atCluster || pinCluster || realClusterByGeo;
  }

  const targetATs = riskLevel !== 'OK'
    ? findBestTargetATs(correctCluster, cepCidade, cepBairro, originAt.assignment_task_id)
    : [];

  return {
    br,
    orderStatus,
    originAtId: originAt.assignment_task_id,
    originCage: originAt.corridor_cage,
    originCluster: atCluster,
    originCity: originAt.city,
    originNeighborhood: originAt.neighborhood,
    originDriver: originAt.driver_name,
    pinLat,
    pinLng,
    pinCluster: pinCluster || '-',
    cep: cep || '-',
    cepLogradouro,
    cepBairro: cepBairro || '-',
    cepCidade: cepCidade || '-',
    realLat,
    realLng,
    realClusterByGeo: realClusterByGeo || '-',
    deviationKm,
    riskScore,
    riskLevel,
    reasons,
    correctCluster: correctCluster || '-',
    targetATs
  };
}

// --- Execução da Conferência das ATs Marcadas ---
btnAuditRun.addEventListener('click', async () => {
  const chosenATs = loadedATs.filter(a => selectedAtIds.has(a.assignment_task_id));
  if (!chosenATs.length) {
    statusLine.textContent = 'Selecione pelo menos uma AT.';
    return;
  }

  const jobs = [];
  const seenBr = new Set();
  chosenATs.forEach(at => {
    at.brs.forEach(br => {
      if (!seenBr.has(br)) {
        seenBr.add(br);
        jobs.push({ br, at });
      }
    });
  });

  if (!jobs.length) {
    statusLine.textContent = 'As ATs selecionadas não possuem BRs listados.';
    return;
  }

  stopped = false;
  sensitiveBlockedCount = 0;
  auditResults = [];
  auditedAtMeta = {};
  chosenATs.forEach(a => { auditedAtMeta[a.assignment_task_id] = a; });
  renderAllViews();

  btnAuditRun.disabled = true;
  btnStop.style.display = 'inline-flex';
  progWrap.style.display = 'block';
  progBar.style.width = '0%';
  statusLine.textContent = `Preparando lote de ${jobs.length} BRs em ${chosenATs.length} AT(s) (CEPs, Collection Pool, Polígonos)...`;

  const csrf = await getCsrfToken();
  const allBrs = jobs.map(j => j.br);
  const dicts = buildHubKnowledgeDictionaries();

  const [, poolMap, awbCepMap] = await Promise.all([
    ensureStatusMaps(csrf),
    fetchCollectionPoolMap(allBrs, csrf),
    fetchBuyerCepMap(allBrs, csrf)
  ]);

  let done = 0;
  const concurrency = 4;
  let idx = 0;

  async function worker() {
    while (idx < jobs.length && !stopped) {
      const job = jobs[idx++];
      let row;
      try {
        row = await auditOneBr(job.br, job.at, csrf, poolMap[job.br], awbCepMap[job.br], dicts);
      } catch (e) {
        row = {
          br: job.br, orderStatus: `Erro: ${e.message}`,
          originAtId: job.at.assignment_task_id, originCage: job.at.corridor_cage,
          originCluster: job.at.cluster, originCity: job.at.city, originNeighborhood: job.at.neighborhood, originDriver: job.at.driver_name,
          pinLat: 0, pinLng: 0, pinCluster: '-', cep: '-', cepLogradouro: '', cepBairro: '-', cepCidade: '-',
          realLat: 0, realLng: 0, realClusterByGeo: '-', deviationKm: 0, riskScore: 0, riskLevel: 'OK',
          reasons: [`Falha na consulta: ${e.message}`], correctCluster: '-', targetATs: []
        };
      }
      auditResults.push(row);
      done++;
      const pct = Math.round((done / jobs.length) * 100);
      progBar.style.width = `${pct}%`;
      statusLine.textContent = `Auditando BRs das ATs: ${done} / ${jobs.length} (${pct}%)`;
      if (done % 6 === 0 || done === jobs.length) {
        renderAllViews();
        scheduleSave();
      }
    }
  }

  await Promise.all(Array.from({ length: Math.min(concurrency, jobs.length) }, worker));

  mapState.initialized = false;
  renderAllViews();
  scheduleSave();
  btnAuditRun.disabled = false;
  btnStop.style.display = 'none';
  const critCnt = auditResults.filter(r => r.riskLevel === 'CRIT').length;
  const warnCnt = auditResults.filter(r => r.riskLevel === 'WARN').length;
  statusLine.textContent = stopped
    ? `Conferência interrompida em ${done}/${jobs.length} BRs.`
    : `Conferência concluída! ${jobs.length} BR(s) em ${chosenATs.length} AT(s) → ${critCnt} Crítico(s) + ${warnCnt} Suspeito(s).`;
});

btnStop.addEventListener('click', () => { stopped = true; });

function getChosenDest(row) {
  if (!row.targetATs || !row.targetATs.length) return null;
  const ov = selectedDestOverride[row.br];
  if (ov) {
    const found = row.targetATs.find(t => t.assignment_task_id === ov);
    if (found) return found;
  }
  return row.targetATs[0];
}

// --- Renderização das Views ---
function renderAllViews() {
  const total = auditResults.length;
  const crits = auditResults.filter(r => r.riskLevel === 'CRIT');
  const warns = auditResults.filter(r => r.riskLevel === 'WARN');
  const flagged = auditResults.filter(r => r.riskLevel !== 'OK').sort((a, b) => b.riskScore - a.riskScore);
  const withDest = flagged.filter(r => getChosenDest(r) != null).length;
  const atCount = Object.keys(auditedAtMeta).length || new Set(auditResults.map(r => r.originAtId)).size;

  kpiAudit.textContent = `${atCount} / ${total}`;
  kpiAtPool.textContent = `${loadedATs.length} ATs indexadas no Hub`;
  kpiCrit.textContent = crits.length;
  kpiCritSub.textContent = total ? `${fmtNum((crits.length / total) * 100, 1)}% dos BRs auditados` : '0%';
  kpiWarn.textContent = warns.length;
  kpiReloc.textContent = withDest;
  kpiNoDest.textContent = `${flagged.length - withDest} sem AT aberta no destino`;

  cntReloc.textContent = flagged.length;
  cntAll.textContent = total;
  btnExportRelocCsv.disabled = flagged.length === 0;
  btnCopyReloc.disabled = flagged.length === 0;
  btnCopyGuide.disabled = flagged.length === 0;
  btnExportAllCsv.disabled = total === 0;

  // Pior Cluster / AT incidente
  const byClusterInc = {};
  flagged.forEach(r => {
    const cl = r.originCluster || r.originAtId;
    if (!byClusterInc[cl]) byClusterInc[cl] = { cl, crit: 0, warn: 0 };
    if (r.riskLevel === 'CRIT') byClusterInc[cl].crit++;
    else byClusterInc[cl].warn++;
  });
  const worst = Object.values(byClusterInc).sort((a, b) => (b.crit * 2 + b.warn) - (a.crit * 2 + a.warn))[0];
  if (worst) {
    kpiWorst.textContent = worst.cl;
    kpiWorstSub.textContent = `${worst.crit} crítico(s) • ${worst.warn} suspeito(s)`;
  } else {
    kpiWorst.textContent = '-';
    kpiWorstSub.textContent = total ? 'Nenhum fora de rota detectado' : 'Aguardando conferência';
  }

  renderRelocTable(flagged);
  renderAtSummaryAndGuide(flagged);
  renderAllTable();

  if (document.getElementById('pane-map').classList.contains('active')) {
    requestMapDraw();
  }
}

function renderRelocTable(flagged) {
  const q = relocSearch.value.trim().toLowerCase();
  const lvl = relocLevelFilter.value;
  const rows = flagged.filter(r => {
    if (lvl === 'CRIT' && r.riskLevel !== 'CRIT') return false;
    if (lvl === 'WARN' && r.riskLevel !== 'WARN') return false;
    if (q) {
      const dest = getChosenDest(r);
      const hay = `${r.br} ${r.originAtId} ${r.originCage} ${r.originCluster} ${r.cep} ${r.cepBairro} ${r.cepCidade} ${r.correctCluster} ${dest ? dest.assignment_task_id + ' ' + dest.corridor_cage : ''}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });

  if (!rows.length) {
    relocBody.innerHTML = '<tr><td colspan="10" class="empty-msg">Nenhum BR fora de rota encontrado para este filtro.</td></tr>';
    return;
  }

  const frag = document.createDocumentFragment();
  rows.forEach(r => {
    const tr = document.createElement('tr');
    const pillCls = r.riskLevel === 'CRIT' ? 'pill-crit' : 'pill-warn';
    const pillLbl = r.riskLevel === 'CRIT' ? `CRÍTICO (${r.riskScore})` : `SUSPEITO (${r.riskScore})`;
    const dest = getChosenDest(r);

    let destHtml = '<span class="at-badge none">Sem AT aberta neste cluster<br/><small>Enviar p/ triagem manual</small></span>';
    if (dest) {
      const hasAlts = r.targetATs.length > 1;
      destHtml = `
        <div class="at-badge dest">
          <span class="cage dest">${escHtml(dest.corridor_cage)}</span> <b>${escHtml(dest.assignment_task_id)}</b><br/>
          ${escHtml(dest.cluster)} &bull; <small>${escHtml(dest.statusName)} (${dest.order_count} pac.)</small><br/>
          <small>${escHtml(dest.driver_name)}</small>
          ${hasAlts ? `<div style="margin-top:4px;"><select class="dest-pick" data-br="${escHtml(r.br)}" style="padding:2px 5px;font-size:10.5px;">${r.targetATs.map(t => `<option value="${escHtml(t.assignment_task_id)}" ${t.assignment_task_id === dest.assignment_task_id ? 'selected' : ''}>${escHtml(t.corridor_cage)} | ${escHtml(t.assignment_task_id)} (${t.statusName}, ${t.order_count}p)</option>`).join('')}</select></div>` : ''}
        </div>
      `;
    }

    tr.innerHTML = `
      <td><span class="pill ${pillCls}">${pillLbl}</span></td>
      <td><b>${escHtml(r.br)}</b><br/><small style="color:#64748b;">${escHtml(r.orderStatus)}</small></td>
      <td>
        <div class="at-badge">
          <span class="cage">${escHtml(r.originCage)}</span> <b>${escHtml(r.originAtId)}</b><br/>
          ${escHtml(r.originCluster)}<br/>
          <small style="color:#64748b;">${escHtml([r.originCity, r.originNeighborhood].filter(Boolean).join(' / '))}</small>
        </div>
      </td>
      <td><b>${escHtml(r.pinCluster)}</b></td>
      <td class="wrap">
        <b>CEP ${escHtml(r.cep)}</b><br/>
        ${escHtml(r.cepLogradouro ? r.cepLogradouro + ' — ' : '')}<b>${escHtml(r.cepBairro)}</b><br/>
        <small style="color:#475569;">${escHtml(r.cepCidade)}</small>
      </td>
      <td class="num"><b>${r.deviationKm ? fmtNum(r.deviationKm, 1) + ' km' : '-'}</b></td>
      <td class="wrap">${r.reasons.map(x => `&bull; ${escHtml(x)}`).join('<br/>')}</td>
      <td><span class="pill pill-blue">${escHtml(r.correctCluster)}</span></td>
      <td>${destHtml}</td>
      <td><button class="btn-sec btn-xs" data-map-br="${escHtml(r.br)}">Mapa</button></td>
    `;
    frag.appendChild(tr);
  });

  relocBody.innerHTML = '';
  relocBody.appendChild(frag);
  relocBody.querySelectorAll('.dest-pick').forEach(sel => {
    sel.addEventListener('change', () => {
      selectedDestOverride[sel.dataset.br] = sel.value;
      renderAllViews();
      scheduleSave();
    });
  });
  relocBody.querySelectorAll('[data-map-br]').forEach(btn => {
    btn.addEventListener('click', () => focusBrOnMap(btn.dataset.mapBr));
  });
}

function renderAtSummaryAndGuide(flagged) {
  const byAt = {};
  auditResults.forEach(r => {
    if (!byAt[r.originAtId]) {
      byAt[r.originAtId] = {
        atId: r.originAtId, cage: r.originCage, cluster: r.originCluster,
        cityNeigh: [r.originCity, r.originNeighborhood].filter(Boolean).join(' / '),
        driver: r.originDriver, total: 0, crit: 0, warn: 0, destCounts: {}
      };
    }
    const a = byAt[r.originAtId];
    a.total++;
    if (r.riskLevel === 'CRIT') a.crit++;
    else if (r.riskLevel === 'WARN') a.warn++;
    if (r.riskLevel !== 'OK') {
      const dest = getChosenDest(r);
      const key = dest ? `${dest.corridor_cage} (${dest.assignment_task_id})` : (r.correctCluster !== '-' ? r.correctCluster : 'Triagem');
      a.destCounts[key] = (a.destCounts[key] || 0) + 1;
    }
  });

  const list = Object.values(byAt).sort((a, b) => (b.crit * 2 + b.warn) - (a.crit * 2 + a.warn));
  if (!list.length) {
    atSummaryBody.innerHTML = '<tr><td colspan="10" class="empty-msg">Nenhuma AT conferida ainda.</td></tr>';
    guideGrid.innerHTML = '<div style="font-size:12.5px;color:#64748b;">Os cards de remanejamento aparecem aqui após conferir as ATs.</div>';
    return;
  }

  atSummaryBody.innerHTML = list.map(a => {
    const rate = a.total ? ((a.crit + a.warn) / a.total) * 100 : 0;
    const destStr = Object.entries(a.destCounts).sort((x, y) => y[1] - x[1]).map(([k, v]) => `${k}: ${v}`).join(', ') || '-';
    return `<tr>
      <td><b>${escHtml(a.atId)}</b></td>
      <td><span class="cage">${escHtml(a.cage)}</span></td>
      <td><b>${escHtml(a.cluster)}</b></td>
      <td>${escHtml(a.cityNeigh || '-')}</td>
      <td style="font-size:11px;color:#475569;">${escHtml(a.driver)}</td>
      <td class="num">${a.total}</td>
      <td class="num" style="color:${a.crit ? '#dc2626' : '#94a3b8'};font-weight:700;">${a.crit}</td>
      <td class="num" style="color:${a.warn ? '#d97706' : '#94a3b8'};font-weight:700;">${a.warn}</td>
      <td class="num"><b>${fmtNum(rate, 1)}%</b></td>
      <td class="wrap">${escHtml(destStr)}</td>
    </tr>`;
  }).join('');

  // Guia Prático de Chão de Hub
  if (!flagged.length) {
    guideGrid.innerHTML = '<div style="font-size:12.5px;color:#0f766e;font-weight:600;">Nenhum pacote fora de rota encontrado para remanejar!</div>';
    return;
  }

  const mode = guideGroupMode.value;
  const groups = {};
  flagged.forEach(r => {
    const dest = getChosenDest(r);
    const key = mode === 'dest'
      ? (dest ? `${dest.corridor_cage} | ${dest.assignment_task_id} (${dest.cluster})` : `SEM AT ABERTA (${r.correctCluster})`)
      : `${r.originCage} | ${r.originAtId} (${r.originCluster})`;
    if (!groups[key]) groups[key] = { title: key, items: [] };
    groups[key].items.push({ r, dest });
  });

  guideGrid.innerHTML = Object.values(groups)
    .sort((a, b) => b.items.length - a.items.length)
    .map(g => `
      <div class="guide-card">
        <div class="guide-head">
          <strong style="font-size:13px;">${mode === 'dest' ? 'Colocar na' : 'Tirar da'} ${escHtml(g.title)}</strong>
          <span class="pill pill-crit">${g.items.length} pacote(s)</span>
        </div>
        ${g.items.map(({ r, dest }) => `
          <div class="guide-row">
            <div style="display:flex;justify-content:space-between;align-items:center;gap:6px;">
              <b>${escHtml(r.br)}</b>
              <span class="pill ${r.riskLevel === 'CRIT' ? 'pill-crit' : 'pill-warn'}">${r.riskLevel === 'CRIT' ? 'Crítico' : 'Suspeito'}</span>
            </div>
            <div style="color:#475569;margin-top:2px;">
              CEP ${escHtml(r.cep)}: <b>${escHtml(r.cepBairro)} (${escHtml(r.cepCidade)})</b>
            </div>
            <div style="margin-top:3px;">
              ${mode === 'dest'
                ? `Vem da: <span class="cage">${escHtml(r.originCage)}</span> <b>${escHtml(r.originAtId)}</b> (${escHtml(r.originCluster)})`
                : (dest
                  ? `Mover para: <span class="cage dest">${escHtml(dest.corridor_cage)}</span> <b>${escHtml(dest.assignment_task_id)}</b> (${escHtml(dest.cluster)})`
                  : `Cluster Correto: <b>${escHtml(r.correctCluster)}</b> (Sem AT aberta)`)}
            </div>
          </div>
        `).join('')}
      </div>
    `).join('');
}

function renderAllTable() {
  const q = allSearch.value.trim().toLowerCase();
  const st = allStatusFilter.value;
  const rows = auditResults.filter(r => {
    if (st !== 'ALL' && r.riskLevel !== st) return false;
    if (q) {
      const dest = getChosenDest(r);
      const hay = `${r.br} ${r.originAtId} ${r.originCluster} ${r.pinCluster} ${r.cep} ${r.cepBairro} ${r.cepCidade} ${r.correctCluster} ${dest ? dest.assignment_task_id : ''}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });

  if (!rows.length) {
    allBody.innerHTML = '<tr><td colspan="13" class="empty-msg">Nenhum BR conferido para este filtro.</td></tr>';
    return;
  }
  const frag = document.createDocumentFragment();
  rows.forEach(r => {
    const dest = getChosenDest(r);
    const pill = r.riskLevel === 'CRIT' ? '<span class="pill pill-crit">CRÍTICO</span>'
      : (r.riskLevel === 'WARN' ? '<span class="pill pill-warn">SUSPEITO</span>' : '<span class="pill pill-ok">OK</span>');
    const tr = document.createElement('tr');
    tr.innerHTML = `
      <td>${pill}</td>
      <td><b>${escHtml(r.br)}</b></td>
      <td>${escHtml(r.originAtId)}</td>
      <td><span class="cage">${escHtml(r.originCage)}</span></td>
      <td>${escHtml(r.originCluster)}</td>
      <td>${escHtml(r.pinCluster)}</td>
      <td>${escHtml(r.cep)}</td>
      <td>${escHtml(r.cepBairro)}</td>
      <td>${escHtml(r.cepCidade)}</td>
      <td class="num">${r.deviationKm ? fmtNum(r.deviationKm, 1) : '-'}</td>
      <td><b>${escHtml(r.correctCluster)}</b></td>
      <td>${dest ? `<span class="cage dest">${escHtml(dest.corridor_cage)}</span> ${escHtml(dest.assignment_task_id)}` : '-'}</td>
      <td>${escHtml(r.orderStatus)}</td>
    `;
    frag.appendChild(tr);
  });
  allBody.innerHTML = '';
  allBody.appendChild(frag);
}

// =========================================================================
// MAPA DE DIVERGÊNCIA (PIN ERRADO -> ENDEREÇO REAL) COM TILES ARCGIS / OSM
// =========================================================================
const mapState = {
  initialized: false,
  centerLat: -3.866956,
  centerLng: -38.530182,
  zoom: 11.2,
  dragging: false,
  dragMoved: false,
  dragStartX: 0,
  dragStartY: 0,
  dragStartLat: 0,
  dragStartLng: 0,
  drawPending: false
};
const tileCache = new Map();

function buildTileUrl(style, z, x, y) {
  if (style === 'osm') return `https://tile.openstreetmap.org/${z}/${x}/${y}.png`;
  if (style === 'arcgis_gray') return `https://server.arcgisonline.com/ArcGIS/rest/services/Canvas/World_Light_Gray_Base/MapServer/tile/${z}/${y}/${x}`;
  if (style === 'arcgis_sat') return `https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/${z}/${y}/${x}`;
  return `https://server.arcgisonline.com/ArcGIS/rest/services/World_Street_Map/MapServer/tile/${z}/${y}/${x}`;
}

function latLngToWorld(lat, lng, zoom) {
  const scale = 256 * Math.pow(2, zoom);
  const x = ((lng + 180) / 360) * scale;
  const s = Math.max(-0.9999, Math.min(0.9999, Math.sin((lat * Math.PI) / 180)));
  const y = (0.5 - Math.log((1 + s) / (1 - s)) / (4 * Math.PI)) * scale;
  return { x, y };
}

function worldToLatLng(x, y, zoom) {
  const scale = 256 * Math.pow(2, zoom);
  const lng = (x / scale) * 360 - 180;
  const n = Math.PI - (2 * Math.PI * y) / scale;
  const lat = (180 / Math.PI) * Math.atan(0.5 * (Math.exp(n) - Math.exp(-n)));
  return { lat, lng };
}

function latLngToScreen(lat, lng) {
  const w = mapCanvas.clientWidth || 800;
  const h = mapCanvas.clientHeight || 600;
  const c = latLngToWorld(mapState.centerLat, mapState.centerLng, mapState.zoom);
  const p = latLngToWorld(lat, lng, mapState.zoom);
  return { x: p.x - c.x + w / 2, y: p.y - c.y + h / 2 };
}

function getTileImage(style, z, tx, ty) {
  const maxT = Math.pow(2, z);
  if (ty < 0 || ty >= maxT) return null;
  const wx = ((tx % maxT) + maxT) % maxT;
  const key = `${style}/${z}/${wx}/${ty}`;
  if (tileCache.has(key)) return tileCache.get(key);
  const img = new Image();
  img.crossOrigin = 'anonymous';
  img.src = buildTileUrl(style, z, wx, ty);
  const rec = { img, loaded: false };
  img.onload = () => { rec.loaded = true; requestMapDraw(); };
  tileCache.set(key, rec);
  return rec;
}

function resizeMapCanvas() {
  const dpr = window.devicePixelRatio || 1;
  const w = mapStage.clientWidth || 800;
  const h = mapStage.clientHeight || 600;
  if (mapCanvas.width !== Math.round(w * dpr) || mapCanvas.height !== Math.round(h * dpr)) {
    mapCanvas.width = Math.round(w * dpr);
    mapCanvas.height = Math.round(h * dpr);
  }
}

function requestMapDraw() {
  if (mapState.drawPending) return;
  mapState.drawPending = true;
  requestAnimationFrame(() => { mapState.drawPending = false; drawMap(); });
}

function fitMapToBounds(minLat, maxLat, minLng, maxLng) {
  const w = Math.max(300, mapStage.clientWidth || 800);
  const h = Math.max(300, mapStage.clientHeight || 600);
  mapState.centerLat = (minLat + maxLat) / 2;
  mapState.centerLng = (minLng + maxLng) / 2;
  const p1 = latLngToWorld(maxLat, minLng, 0);
  const p2 = latLngToWorld(minLat, maxLng, 0);
  const zX = Math.log2((w * 0.8) / Math.max(1e-6, Math.abs(p2.x - p1.x)));
  const zY = Math.log2((h * 0.8) / Math.max(1e-6, Math.abs(p2.y - p1.y)));
  mapState.zoom = Math.max(9.2, Math.min(15.2, Math.min(zX, zY)));
  mapState.initialized = true;
  requestMapDraw();
}

function fitMapToAudit() {
  const pts = [];
  const hubLat = currentHubInfo.lat, hubLng = currentHubInfo.lng;
  const list = chkMapOnlyFlagged.checked ? auditResults.filter(r => r.riskLevel !== 'OK') : auditResults;
  list.forEach(r => {
    if (r.pinLat && r.pinLng && (!hubLat || haversineKm(hubLat, hubLng, r.pinLat, r.pinLng) < 95)) {
      pts.push({ lat: r.pinLat, lng: r.pinLng });
    }
    if (r.realLat && r.realLng && (!hubLat || haversineKm(hubLat, hubLng, r.realLat, r.realLng) < 95)) {
      pts.push({ lat: r.realLat, lng: r.realLng });
    }
  });
  if (hubLat && hubLng) pts.push({ lat: hubLat, lng: hubLng });
  if (pts.length >= 2) {
    const lats = pts.map(p => p.lat).sort((a, b) => a - b);
    const lngs = pts.map(p => p.lng).sort((a, b) => a - b);
    fitMapToBounds(lats[0], lats[lats.length - 1], lngs[0], lngs[lngs.length - 1]);
  } else {
    mapState.initialized = true;
    requestMapDraw();
  }
}

function focusBrOnMap(brId) {
  switchTab('map');
  selectedMapBr = brId;
  const row = auditResults.find(r => r.br === brId);
  if (row) renderMapSideBr(row);
  if (row && row.pinLat && row.pinLng && row.realLat && row.realLng) {
    setTimeout(() => {
      resizeMapCanvas();
      fitMapToBounds(
        Math.min(row.pinLat, row.realLat), Math.max(row.pinLat, row.realLat),
        Math.min(row.pinLng, row.realLng), Math.max(row.pinLng, row.realLng)
      );
    }, 40);
  } else if (row && row.pinLat && row.pinLng) {
    mapState.centerLat = row.pinLat;
    mapState.centerLng = row.pinLng;
    mapState.zoom = 13.5;
    mapState.initialized = true;
    setTimeout(() => { resizeMapCanvas(); requestMapDraw(); }, 40);
  }
}

function drawMap() {
  resizeMapCanvas();
  const dpr = window.devicePixelRatio || 1;
  const w = mapCanvas.clientWidth || 800;
  const h = mapCanvas.clientHeight || 600;
  const ctx = mapCanvas.getContext('2d');
  ctx.save();
  ctx.scale(dpr, dpr);
  ctx.fillStyle = '#dce4ee';
  ctx.fillRect(0, 0, w, h);

  // Tiles com fallback do pai
  const style = mapStyleEl.value;
  const zInt = Math.max(8, Math.min(18, Math.floor(mapState.zoom)));
  const cWorld = latLngToWorld(mapState.centerLat, mapState.centerLng, zInt);
  const scaleFactor = Math.pow(2, mapState.zoom - zInt);
  const tilePx = 256 * scaleFactor;
  const minTx = Math.floor((cWorld.x - (w / 2) / scaleFactor) / 256) - 1;
  const maxTx = Math.ceil((cWorld.x + (w / 2) / scaleFactor) / 256) + 1;
  const minTy = Math.floor((cWorld.y - (h / 2) / scaleFactor) / 256) - 1;
  const maxTy = Math.ceil((cWorld.y + (h / 2) / scaleFactor) / 256) + 1;

  for (let tx = minTx; tx <= maxTx; tx++) {
    for (let ty = minTy; ty <= maxTy; ty++) {
      const sx = (tx * 256 - cWorld.x) * scaleFactor + w / 2;
      const sy = (ty * 256 - cWorld.y) * scaleFactor + h / 2;
      const rec = getTileImage(style, zInt, tx, ty);
      if (rec && rec.loaded) {
        ctx.drawImage(rec.img, sx, sy, tilePx + 0.6, tilePx + 0.6);
      } else {
        for (let dz = 1; dz <= 3; dz++) {
          const pz = zInt - dz;
          if (pz < 8) break;
          const div = Math.pow(2, dz);
          const maxP = Math.pow(2, pz);
          const ptx = ((Math.floor(tx / div) % maxP) + maxP) % maxP;
          const pty = Math.floor(ty / div);
          const pRec = tileCache.get(`${style}/${pz}/${ptx}/${pty}`);
          if (pRec && pRec.loaded) {
            const sub = 256 / div;
            ctx.drawImage(pRec.img, (((tx % div) + div) % div) * sub, (((ty % div) + div) % div) * sub, sub, sub, sx, sy, tilePx + 0.6, tilePx + 0.6);
            break;
          }
        }
      }
    }
  }

  // Polígonos
  const auditedSet = new Set(auditResults.map(r => r.originCluster));
  const targetSet = new Set(auditResults.filter(r => r.riskLevel !== 'OK').map(r => r.correctCluster));
  if (chkMapPolys.checked && hubClusters.length) {
    hubClusters.forEach(c => {
      const name = c.cluster_name || '';
      const geo = c.cluster_geo_info;
      if (!geo || !geo.coordinates) return;
      const rings = geo.type === 'Polygon' ? [geo.coordinates[0]] : geo.coordinates.map(p => p[0]);
      ctx.beginPath();
      rings.forEach(ring => {
        (ring || []).forEach((pt, idx) => {
          const sp = latLngToScreen(pt[1], pt[0]);
          if (idx === 0) ctx.moveTo(sp.x, sp.y);
          else ctx.lineTo(sp.x, sp.y);
        });
        ctx.closePath();
      });
      if (auditedSet.has(name)) {
        ctx.fillStyle = 'rgba(239, 68, 68, 0.14)';
        ctx.fill();
        ctx.strokeStyle = 'rgba(220, 38, 38, 0.65)';
        ctx.lineWidth = 1.6;
      } else if (targetSet.has(name)) {
        ctx.fillStyle = 'rgba(15, 118, 110, 0.14)';
        ctx.fill();
        ctx.strokeStyle = 'rgba(15, 118, 110, 0.65)';
        ctx.lineWidth = 1.6;
      } else {
        ctx.strokeStyle = 'rgba(100, 116, 139, 0.30)';
        ctx.lineWidth = 0.8;
      }
      ctx.stroke();
    });
  }

  // Vetores & Pinos
  const list = chkMapOnlyFlagged.checked ? auditResults.filter(r => r.riskLevel !== 'OK') : auditResults;
  list.forEach(r => {
    const isSel = r.br === selectedMapBr;
    const isFlag = r.riskLevel !== 'OK';
    if (chkMapVectors.checked && isFlag && r.pinLat && r.pinLng && r.realLat && r.realLng) {
      const p1 = latLngToScreen(r.pinLat, r.pinLng);
      const p2 = latLngToScreen(r.realLat, r.realLng);
      ctx.beginPath();
      ctx.moveTo(p1.x, p1.y);
      ctx.lineTo(p2.x, p2.y);
      ctx.strokeStyle = isSel ? '#0f172a' : (r.riskLevel === 'CRIT' ? 'rgba(220,38,38,0.82)' : 'rgba(217,119,6,0.75)');
      ctx.lineWidth = isSel ? 3.2 : 1.8;
      ctx.setLineDash([5, 4]);
      ctx.stroke();
      ctx.setLineDash([]);

      // Diamante no Local Real (CEP)
      ctx.save();
      ctx.translate(p2.x, p2.y);
      ctx.rotate(Math.PI / 4);
      const sz = isSel ? 7 : 5;
      ctx.fillStyle = '#0f766e';
      ctx.fillRect(-sz, -sz, sz * 2, sz * 2);
      ctx.strokeStyle = '#fff';
      ctx.lineWidth = 1.5;
      ctx.strokeRect(-sz, -sz, sz * 2, sz * 2);
      ctx.restore();
    }

    if (r.pinLat && r.pinLng) {
      const sp = latLngToScreen(r.pinLat, r.pinLng);
      ctx.beginPath();
      ctx.arc(sp.x, sp.y, isSel ? 8 : (isFlag ? 5.5 : 3.5), 0, Math.PI * 2);
      ctx.fillStyle = r.riskLevel === 'CRIT' ? '#dc2626' : (r.riskLevel === 'WARN' ? '#d97706' : '#16a34a');
      ctx.fill();
      ctx.strokeStyle = isSel ? '#0f172a' : '#fff';
      ctx.lineWidth = isSel ? 2.5 : 1.3;
      ctx.stroke();
    }
  });

  // Hub
  if (currentHubInfo.lat && currentHubInfo.lng) {
    const hp = latLngToScreen(currentHubInfo.lat, currentHubInfo.lng);
    ctx.beginPath();
    ctx.arc(hp.x, hp.y, 9, 0, Math.PI * 2);
    ctx.fillStyle = '#2563eb';
    ctx.fill();
    ctx.strokeStyle = '#fff';
    ctx.lineWidth = 2.5;
    ctx.stroke();
  }

  ctx.restore();
}

function renderMapSideBr(r) {
  const dest = getChosenDest(r);
  mapSide.innerHTML = `
    <div style="display:flex;justify-content:space-between;align-items:center;">
      <h3 style="margin:0;font-size:15px;">${escHtml(r.br)}</h3>
      <span class="pill ${r.riskLevel === 'CRIT' ? 'pill-crit' : (r.riskLevel === 'WARN' ? 'pill-warn' : 'pill-ok')}">${r.riskLevel} (${r.riskScore} pts)</span>
    </div>
    <div class="at-badge">
      <b>AT Origem:</b> <span class="cage">${escHtml(r.originCage)}</span> ${escHtml(r.originAtId)}<br/>
      Cluster AT: <b>${escHtml(r.originCluster)}</b><br/>
      Cluster onde o Pin caiu: <b>${escHtml(r.pinCluster)}</b>
    </div>
    <div class="at-badge" style="background:#f8fafc;">
      <b>CEP Real Destinatário:</b> ${escHtml(r.cep)}<br/>
      ${escHtml(r.cepLogradouro ? r.cepLogradouro + ' — ' : '')}<b>${escHtml(r.cepBairro)}</b><br/>
      Cidade: <b>${escHtml(r.cepCidade)}</b><br/>
      Desvio Pin &rarr; Local Real: <b>${r.deviationKm ? fmtNum(r.deviationKm, 1) + ' km' : '-'}</b>
    </div>
    <div style="font-size:12px;line-height:1.45;color:#334155;">
      <b>Motivos detectados:</b><br/>
      ${r.reasons.length ? r.reasons.map(x => `&bull; ${escHtml(x)}`).join('<br/>') : 'Sem divergências.'}
    </div>
    <div class="at-badge ${dest ? 'dest' : 'none'}">
      <b>Cluster Correto:</b> ${escHtml(r.correctCluster)}<br/>
      ${dest
        ? `<b>AT Destino Sugerida:</b> <span class="cage dest">${escHtml(dest.corridor_cage)}</span> <b>${escHtml(dest.assignment_task_id)}</b><br/>Status: ${escHtml(dest.statusName)} (${dest.order_count} pac.) &bull; Driver: ${escHtml(dest.driver_name)}`
        : 'Nenhuma AT aberta encontrada neste cluster.'}
    </div>
  `;
}

// Eventos do Mapa
function findBrPinAt(sx, sy) {
  const list = chkMapOnlyFlagged.checked ? auditResults.filter(r => r.riskLevel !== 'OK') : auditResults;
  let best = null, bestD = 12;
  list.forEach(r => {
    if (r.pinLat && r.pinLng) {
      const sp = latLngToScreen(r.pinLat, r.pinLng);
      const d = Math.hypot(sp.x - sx, sp.y - sy);
      if (d < bestD) { bestD = d; best = r; }
    }
    if (r.realLat && r.realLng) {
      const sp2 = latLngToScreen(r.realLat, r.realLng);
      const d2 = Math.hypot(sp2.x - sx, sp2.y - sy);
      if (d2 < bestD) { bestD = d2; best = r; }
    }
  });
  return best;
}

mapCanvas.addEventListener('mousedown', e => {
  mapState.dragging = true;
  mapState.dragMoved = false;
  mapState.dragStartX = e.clientX;
  mapState.dragStartY = e.clientY;
  mapState.dragStartLat = mapState.centerLat;
  mapState.dragStartLng = mapState.centerLng;
});
window.addEventListener('mouseup', () => { mapState.dragging = false; });

mapCanvas.addEventListener('mousemove', e => {
  const rect = mapCanvas.getBoundingClientRect();
  const sx = e.clientX - rect.left;
  const sy = e.clientY - rect.top;
  if (mapState.dragging) {
    const dx = e.clientX - mapState.dragStartX;
    const dy = e.clientY - mapState.dragStartY;
    if (Math.abs(dx) > 3 || Math.abs(dy) > 3) mapState.dragMoved = true;
    const sw = latLngToWorld(mapState.dragStartLat, mapState.dragStartLng, mapState.zoom);
    const nll = worldToLatLng(sw.x - dx, sw.y - dy, mapState.zoom);
    mapState.centerLat = nll.lat;
    mapState.centerLng = nll.lng;
    mapTooltip.style.display = 'none';
    requestMapDraw();
    return;
  }
  const hit = findBrPinAt(sx, sy);
  if (hit) {
    const dest = getChosenDest(hit);
    mapTooltip.innerHTML = `<b>${escHtml(hit.br)}</b> (${hit.riskLevel})<br/>Origem: <b>${escHtml(hit.originCage)} | ${escHtml(hit.originAtId)}</b> (${escHtml(hit.originCluster)})<br/>Real (CEP ${escHtml(hit.cep)}): <b>${escHtml(hit.cepBairro)} / ${escHtml(hit.cepCidade)}</b><br/>Destino: <b>${dest ? `${escHtml(dest.corridor_cage)} | ${escHtml(dest.assignment_task_id)}` : escHtml(hit.correctCluster)}</b>`;
    mapTooltip.style.left = `${Math.min(rect.width - 265, sx + 14)}px`;
    mapTooltip.style.top = `${Math.max(10, sy - 14)}px`;
    mapTooltip.style.display = 'block';
  } else {
    mapTooltip.style.display = 'none';
  }
});

mapCanvas.addEventListener('click', e => {
  if (mapState.dragMoved) return;
  const rect = mapCanvas.getBoundingClientRect();
  const hit = findBrPinAt(e.clientX - rect.left, e.clientY - rect.top);
  if (hit) {
    selectedMapBr = hit.br;
    renderMapSideBr(hit);
    requestMapDraw();
  }
});

mapCanvas.addEventListener('wheel', e => {
  e.preventDefault();
  const rect = mapCanvas.getBoundingClientRect();
  const sx = e.clientX - rect.left;
  const sy = e.clientY - rect.top;
  const w = mapCanvas.clientWidth || 800;
  const h = mapCanvas.clientHeight || 600;
  const c0 = latLngToWorld(mapState.centerLat, mapState.centerLng, mapState.zoom);
  const before = worldToLatLng(c0.x + (sx - w / 2), c0.y + (sy - h / 2), mapState.zoom);
  let dy = e.deltaY;
  if (e.deltaMode === 1) dy *= 24;
  const delta = Math.max(-0.22, Math.min(0.22, -dy * (e.ctrlKey ? 0.008 : 0.0022)));
  if (Math.abs(delta) < 0.001) return;
  mapState.zoom = Math.max(8, Math.min(18, mapState.zoom + delta));
  const c1 = latLngToWorld(mapState.centerLat, mapState.centerLng, mapState.zoom);
  const after = worldToLatLng(c1.x + (sx - w / 2), c1.y + (sy - h / 2), mapState.zoom);
  mapState.centerLat += before.lat - after.lat;
  mapState.centerLng += before.lng - after.lng;
  requestMapDraw();
}, { passive: false });

btnZoomIn.addEventListener('click', () => { mapState.zoom = Math.min(18, Math.floor(mapState.zoom) + 1); requestMapDraw(); });
btnZoomOut.addEventListener('click', () => { mapState.zoom = Math.max(8, Math.ceil(mapState.zoom) - 1); requestMapDraw(); });
btnMapFit.addEventListener('click', fitMapToAudit);
btnMapPng.addEventListener('click', () => {
  drawMap();
  const a = document.createElement('a');
  a.href = mapCanvas.toDataURL('image/png');
  a.download = `spx_auditoria_fora_de_rota_${new Date().toISOString().slice(0, 10)}.png`;
  a.click();
});
[mapStyleEl, chkMapPolys, chkMapVectors, chkMapOnlyFlagged].forEach(el => el.addEventListener('change', requestMapDraw));

// --- Exportações & Filtros ---
function downloadCsv(filename, header, rows) {
  const lines = [header.join(';'), ...rows.map(r => r.map(v => `"${String(v).replace(/"/g, '""')}"`).join(';'))];
  const blob = new Blob(['\uFEFF' + lines.join('\n')], { type: 'text/csv;charset=utf-8;' });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  a.click();
  URL.revokeObjectURL(url);
}

btnExportRelocCsv.addEventListener('click', () => {
  const flagged = auditResults.filter(r => r.riskLevel !== 'OK').sort((a, b) => b.riskScore - a.riskScore);
  const header = ['Risco', 'Score', 'BR', 'AT Origem', 'Gaiola Origem', 'Cluster AT', 'Cluster Pin', 'CEP Real', 'Endereco ViaCEP', 'Bairro Real', 'Cidade Real', 'Desvio (km)', 'Motivo', 'Cluster Correto', 'AT Destino', 'Gaiola Destino', 'Motorista Destino'];
  const rows = flagged.map(r => {
    const dest = getChosenDest(r);
    return [
      r.riskLevel, r.riskScore, r.br, r.originAtId, r.originCage, r.originCluster, r.pinCluster,
      r.cep, r.cepLogradouro, r.cepBairro, r.cepCidade, r.deviationKm ? fmtNum(r.deviationKm, 1) : '',
      r.reasons.join(' | '), r.correctCluster, dest ? dest.assignment_task_id : '-', dest ? dest.corridor_cage : '-', dest ? dest.driver_name : '-'
    ];
  });
  downloadCsv(`spx_plano_realocacao_${new Date().toISOString().slice(0, 10)}.csv`, header, rows);
});

btnExportAllCsv.addEventListener('click', () => {
  const header = ['Risco', 'BR', 'AT Origem', 'Gaiola', 'Cluster AT', 'Cluster Pin', 'CEP', 'Bairro Real', 'Cidade Real', 'Desvio (km)', 'Cluster Correto', 'AT Destino', 'Gaiola Destino', 'Status Pedido'];
  const rows = auditResults.map(r => {
    const dest = getChosenDest(r);
    return [
      r.riskLevel, r.br, r.originAtId, r.originCage, r.originCluster, r.pinCluster,
      r.cep, r.cepBairro, r.cepCidade, r.deviationKm ? fmtNum(r.deviationKm, 1) : '',
      r.correctCluster, dest ? dest.assignment_task_id : '-', dest ? dest.corridor_cage : '-', r.orderStatus
    ];
  });
  downloadCsv(`spx_auditoria_completa_${new Date().toISOString().slice(0, 10)}.csv`, header, rows);
});

btnCopyReloc.addEventListener('click', async () => {
  const flagged = auditResults.filter(r => r.riskLevel !== 'OK').sort((a, b) => b.riskScore - a.riskScore);
  const lines = ['BR\tRisco\tAT Origem\tGaiola Origem\tCEP\tBairro/Cidade Real\tCluster Correto\tAT Destino\tGaiola Destino'];
  flagged.forEach(r => {
    const dest = getChosenDest(r);
    lines.push([r.br, r.riskLevel, r.originAtId, r.originCage, r.cep, `${r.cepBairro} / ${r.cepCidade}`, r.correctCluster, dest ? dest.assignment_task_id : '-', dest ? dest.corridor_cage : '-'].join('\t'));
  });
  await navigator.clipboard.writeText(lines.join('\n'));
  statusLine.textContent = 'Plano de Realocação copiado!';
});

btnCopyGuide.addEventListener('click', async () => {
  const flagged = auditResults.filter(r => r.riskLevel !== 'OK');
  if (!flagged.length) return;
  const byOrigin = {};
  flagged.forEach(r => {
    const k = `${r.originCage} | ${r.originAtId} (${r.originCluster})`;
    if (!byOrigin[k]) byOrigin[k] = [];
    byOrigin[k].push(r);
  });
  const lines = [`GUIA DE CONFERENCIA & REALOCACAO FORA DE ROTA (${currentHubInfo.name || 'SPX'})`, `Total suspeitos: ${flagged.length}`, ''];
  Object.entries(byOrigin).forEach(([k, items]) => {
    lines.push(`TIRAR DE: ${k} (${items.length} pac.)`);
    items.forEach(r => {
      const dest = getChosenDest(r);
      const dTxt = dest ? `${dest.corridor_cage} | ${dest.assignment_task_id} (${dest.cluster})` : `${r.correctCluster} (Sem AT aberta)`;
      lines.push(`  - ${r.br} | CEP ${r.cep} (${r.cepBairro}/${r.cepCidade}) -> MOVER PARA: ${dTxt}`);
    });
    lines.push('');
  });
  await navigator.clipboard.writeText(lines.join('\n'));
  statusLine.textContent = 'Guia de Remanejamento copiado para WhatsApp!';
});

btnClearAll.addEventListener('click', () => {
  auditResults = [];
  auditedAtMeta = {};
  selectedDestOverride = {};
  selectedAtIds.clear();
  selectedMapBr = '';
  progWrap.style.display = 'none';
  chrome.storage.local.remove([STORAGE_KEY], () => { savedTag.textContent = 'Memória limpa'; });
  renderAtPicker();
  renderAllViews();
  statusLine.textContent = 'Dados limpos.';
});

[relocSearch, relocLevelFilter, guideGroupMode, allSearch, allStatusFilter].forEach(el => {
  el.addEventListener('input', renderAllViews);
  el.addEventListener('change', renderAllViews);
});
chkOnlyOpenDest.addEventListener('change', () => {
  auditResults.forEach(r => {
    if (r.riskLevel !== 'OK') {
      r.targetATs = findBestTargetATs(r.correctCluster, r.cepCidade, r.cepBairro, r.originAtId);
    }
  });
  renderAllViews();
  scheduleSave();
});
atIdInput.addEventListener('input', scheduleSave);

loadSavedState();
