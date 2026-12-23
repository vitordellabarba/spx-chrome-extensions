const STORAGE_KEY = 'spx_batch_volumetria_v2';

const brInput = document.getElementById('brInput');
const btnRun = document.getElementById('btnRun');
const btnStop = document.getElementById('btnStop');
const fileInput = document.getElementById('fileInput');
const btnClear = document.getElementById('btnClear');
const progWrap = document.getElementById('progWrap');
const progBar = document.getElementById('progBar');
const statusLine = document.getElementById('statusLine');
const savedTag = document.getElementById('savedTag');
const hubTag = document.getElementById('hubTag');

const filterSearch = document.getElementById('filterSearch');
const filterSize = document.getElementById('filterSize');
const btnCsv = document.getElementById('btnCsv');
const btnCopy = document.getElementById('btnCopy');
const tblBody = document.getElementById('tblBody');

const radarSearch = document.getElementById('radarSearch');
const clusterSortEl = document.getElementById('clusterSort');
const btnClusterCsv = document.getElementById('btnClusterCsv');
const btnClusterCopy = document.getElementById('btnClusterCopy');
const clusterBody = document.getElementById('clusterBody');
const geoColTitle = document.getElementById('geoColTitle');
const geoSubTitle = document.getElementById('geoSubTitle');

const radarParetoSub = document.getElementById('radarParetoSub');
const radarPodium = document.getElementById('radarPodium');
const radarDiag = document.getElementById('radarDiag');
const btnCopyExec = document.getElementById('btnCopyExec');
const btnOpenMapTop = document.getElementById('btnOpenMapTop');
const top10Card = document.getElementById('top10Card');
const top10Title = document.getElementById('top10Title');
const top10Sub = document.getElementById('top10Sub');
const top10Grid = document.getElementById('top10Grid');
const btnCopyTop10 = document.getElementById('btnCopyTop10');

const ctCountEl = document.getElementById('ctCount');
const btnLoadRoutes = document.getElementById('btnLoadRoutes');
const routeStatus = document.getElementById('routeStatus');
const btnRouteCsv = document.getElementById('btnRouteCsv');
const btnRouteCopy = document.getElementById('btnRouteCopy');
const routeBody = document.getElementById('routeBody');

const kpiTotal = document.getElementById('kpiTotal');
const kpiClusters = document.getElementById('kpiClusters');
const kpiBulky = document.getElementById('kpiBulky');
const kpiBulkyPct = document.getElementById('kpiBulkyPct');
const kpiTopCluster = document.getElementById('kpiTopCluster');
const kpiTopClusterSub = document.getElementById('kpiTopClusterSub');
const kpiVol = document.getElementById('kpiVol');
const kpiVolBulkySub = document.getElementById('kpiVolBulkySub');
const kpiWeightVal = document.getElementById('kpiWeightVal');
const kpiWeightSub = document.getElementById('kpiWeightSub');
const cntBrs = document.getElementById('cntBrs');
const cntClusters = document.getElementById('cntClusters');

// Map elements
const mapStage = document.getElementById('mapStage');
const mapCanvas = document.getElementById('mapCanvas');
const mapTooltip = document.getElementById('mapTooltip');
const mapSide = document.getElementById('mapSide');
const mapMetricEl = document.getElementById('mapMetric');
const mapStyleEl = document.getElementById('mapStyle');
const chkPolys = document.getElementById('chkPolys');
const chkPins = document.getElementById('chkPins');
const chkOnlyVol = document.getElementById('chkOnlyVol');
const chkLabels = document.getElementById('chkLabels');
const chkRings = document.getElementById('chkRings');
const legendTitle = document.getElementById('legendTitle');
const btnZoomIn = document.getElementById('btnZoomIn');
const btnZoomOut = document.getElementById('btnZoomOut');
const btnMapFit = document.getElementById('btnMapFit');
const btnMapHub = document.getElementById('btnMapHub');
const btnMapPng = document.getElementById('btnMapPng');

let results = [];
let routeSummary = [];
let stopped = false;
let statusMap = null;
let orderMap = null;
let sizeTypeMap = null;
let activeGeoLevel = 'cluster'; // 'cluster' | 'bairro' | 'cidade'
let currentHubInfo = { stationId: 0, name: '', lat: 0, lng: 0 };
let activeHubClusters = [];
let selectedMapCluster = '';

const stationClusterCache = {};
const cepCache = {};
const geoCache = {};
let sensitiveBlockedCount = 0;

const VOLUMINOUS_TYPES = new Set(['Large', 'Quasi Bulky', 'Bulky', 'Out of Standard']);

const DEFAULT_SIZE_TYPE_MAP = {
  1: 'Out of Standard',
  2: 'Small',
  3: 'Medium',
  4: 'Large',
  5: 'Quasi Bulky',
  6: 'Bulky',
  7: 'Extra Small'
};

function formatSizeTypeName(raw) {
  if (!raw) return '-';
  const mapPretty = {
    OUT_OF_STANDARD: 'Out of Standard',
    SMALL: 'Small',
    MEDIUM: 'Medium',
    LARGE: 'Large',
    QUASI_BULKY: 'Quasi Bulky',
    BULKY: 'Bulky',
    EXTRA_SMALL: 'Extra Small'
  };
  const key = String(raw).trim().toUpperCase();
  if (mapPretty[key]) return mapPretty[key];
  return String(raw)
    .toLowerCase()
    .replace(/_/g, ' ')
    .replace(/\b\w/g, c => c.toUpperCase());
}

function formatCep(raw) {
  if (!raw) return '';
  const digits = String(raw).replace(/\D/g, '');
  if (digits.length !== 8 || /^0+$/.test(digits)) return '';
  return `${digits.slice(0, 5)}-${digits.slice(5)}`;
}

function fmtNum(val, dec = 2) {
  const n = Number(val);
  if (!Number.isFinite(n)) return '-';
  return n.toLocaleString('pt-BR', { minimumFractionDigits: dec, maximumFractionDigits: dec });
}

function fmtCsvNum(val, dec = 4) {
  const n = Number(val);
  if (!Number.isFinite(n)) return '';
  return n.toFixed(dec).replace('.', ',');
}

function escHtml(s) {
  return String(s == null ? '' : s)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function parseBrs(text) {
  const tokens = text.split(/[\s,;]+/).map(s => s.trim().toUpperCase()).filter(Boolean);
  return Array.from(new Set(tokens));
}

function haversineKm(lat1, lng1, lat2, lng2) {
  if (!lat1 || !lng1 || !lat2 || !lng2) return 0;
  const R = 6371;
  const toRad = d => (d * Math.PI) / 180;
  const dLat = toRad(lat2 - lat1);
  const dLng = toRad(lng2 - lng1);
  const a = Math.sin(dLat / 2) ** 2 +
    Math.cos(toRad(lat1)) * Math.cos(toRad(lat2)) * Math.sin(dLng / 2) ** 2;
  return 2 * R * Math.asin(Math.sqrt(a));
}

function getPolygonCentroid(geo) {
  if (!geo || !geo.coordinates) return null;
  let ring = null;
  if (geo.type === 'Polygon' && geo.coordinates.length) ring = geo.coordinates[0];
  else if (geo.type === 'MultiPolygon' && geo.coordinates.length && geo.coordinates[0].length) ring = geo.coordinates[0][0];
  if (!ring || !ring.length) return null;
  let sumLng = 0, sumLat = 0;
  for (const pt of ring) {
    sumLng += pt[0];
    sumLat += pt[1];
  }
  return { lat: sumLat / ring.length, lng: sumLng / ring.length };
}

function getClusterCenterMap() {
  const map = {};
  activeHubClusters.forEach(c => {
    if (!c.cluster_name) return;
    const ctr = getPolygonCentroid(c.cluster_geo_info);
    if (ctr) map[c.cluster_name] = ctr;
  });
  return map;
}

// --- Persistência local (chrome.storage.local) ---
let saveTimer = null;
function scheduleSave() {
  if (saveTimer) clearTimeout(saveTimer);
  saveTimer = setTimeout(() => {
    const payload = {
      brInputText: brInput.value,
      results,
      routeSummary,
      mapStyle: mapStyleEl.value,
      savedAt: new Date().toLocaleTimeString('pt-BR')
    };
    chrome.storage.local.set({ [STORAGE_KEY]: payload }, () => {
      savedTag.textContent = `Salvo na memória (${payload.savedAt})`;
    });
  }, 250);
}

function loadSavedState() {
  chrome.storage.local.get([STORAGE_KEY], data => {
    const st = data && data[STORAGE_KEY];
    if (st) {
      if (st.brInputText) brInput.value = st.brInputText;
      if (st.mapStyle && mapStyleEl.querySelector(`option[value="${st.mapStyle}"]`)) {
        mapStyleEl.value = st.mapStyle;
      }
      if (Array.isArray(st.results)) results = st.results;
      if (Array.isArray(st.routeSummary)) routeSummary = st.routeSummary;
      if (st.savedAt) savedTag.textContent = `Restaurado (${st.savedAt})`;
      if (results.length) {
        statusLine.textContent = `Dados restaurados da memória: ${results.length} BR(s).`;
      }
    }
    renderAll();
    renderRoutes();
    initHubContext();
  });
}

// --- Navegação de Abas ---
function switchTab(tabName) {
  document.querySelectorAll('.tab-btn').forEach(b => b.classList.toggle('active', b.dataset.tab === tabName));
  document.querySelectorAll('.tab-pane').forEach(p => p.classList.toggle('active', p.id === `pane-${tabName}`));
  if (tabName === 'map') {
    setTimeout(() => {
      resizeMapCanvas();
      if (!mapState.initialized) fitMapToBatch();
      else requestMapDraw();
    }, 30);
  }
}

document.querySelectorAll('.tab-btn').forEach(btn => {
  btn.addEventListener('click', () => switchTab(btn.dataset.tab));
});

document.querySelectorAll('#geoLevelSeg .seg-btn').forEach(btn => {
  btn.addEventListener('click', () => {
    activeGeoLevel = btn.dataset.level;
    document.querySelectorAll('#geoLevelSeg .seg-btn').forEach(b => b.classList.toggle('active', b === btn));
    renderAll();
  });
});

// --- API SPX ---
async function getCsrfToken() {
  const cookies = await chrome.cookies.getAll({ url: 'https://spx.shopee.com.br/' });
  const c = cookies.find(x => x.name === 'csrftoken' || x.name === 'CSRF_TOKEN');
  return c ? decodeURIComponent(c.value) : '';
}

async function apiGet(path, csrf) {
  const res = await fetch(`https://spx.shopee.com.br${path}`, {
    method: 'GET',
    credentials: 'include',
    headers: {
      'accept': 'application/json,text/plain,*/*',
      'app': 'FMS Portal',
      'x-csrftoken': csrf
    }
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
    headers: {
      'accept': 'application/json,text/plain,*/*',
      'content-type': 'application/json;charset=UTF-8',
      'app': 'FMS Portal',
      'x-csrftoken': csrf
    },
    body: JSON.stringify(body)
  });
  if (!res.ok) throw new Error(`HTTP ${res.status}`);
  const json = await res.json();
  if (json.retcode !== 0) throw new Error(json.message || `Erro ${json.retcode}`);
  return json.data || {};
}

async function initHubContext(overrideStationId) {
  try {
    const csrf = await getCsrfToken();
    let stId = overrideStationId || currentHubInfo.stationId;
    let stName = currentHubInfo.name;
    if (!stId) {
      const st = await apiGet('/api/admin/basicserver/current_user/current_station_info', csrf);
      stId = st.current_station_id || 0;
      stName = st.current_station_name || '';
    }
    if (!stId) {
      hubTag.textContent = 'Hub: abra uma aba da SPX logada';
      return;
    }
    const [det, clusters] = await Promise.all([
      apiGet(`/api/admin/networkroute/site_management/station/details?station_id=${stId}`, csrf).catch(() => ({})),
      getStationClusters(stId, csrf)
    ]);
    currentHubInfo = {
      stationId: stId,
      name: det.station_name || stName || `Station ${stId}`,
      lat: Number(det.latitude || 0),
      lng: Number(det.longitude || 0)
    };
    activeHubClusters = clusters || [];
    hubTag.textContent = `Hub: ${currentHubInfo.name} (${activeHubClusters.length} clusters)`;
    renderAll();
    if (document.getElementById('pane-map').classList.contains('active')) {
      fitMapToBatch();
    }
  } catch (_) {
    hubTag.textContent = 'Hub: conecte na SPX';
  }
}

async function ensureConfigMaps(csrf) {
  if (statusMap && orderMap && sizeTypeMap) return;
  statusMap = {};
  orderMap = {};
  sizeTypeMap = { ...DEFAULT_SIZE_TYPE_MAP };

  await Promise.all([
    apiGet('/api/track/admin/config/list', csrf).then(d => {
      const ts = d.tracking_status || d.tracking_status_list || {};
      Object.keys(ts).forEach(k => { statusMap[ts[k]] = k; });
      const os = d.order_tracking_status || {};
      Object.keys(os).forEach(k => { orderMap[os[k]] = k; });
    }).catch(() => {}),
    apiGet('/api/fleet_order/config/list', csrf).then(d => {
      const st = d.size_type || {};
      Object.keys(st).forEach(k => { sizeTypeMap[st[k]] = formatSizeTypeName(k); });
    }).catch(() => {})
  ]);
}

async function getStationClusters(stationId, csrf) {
  if (!stationId) return [];
  if (stationClusterCache[stationId]) return stationClusterCache[stationId];
  const promise = apiGet(`/api/spx/smartsorting/zone/lm_cluster/station_cluster?station_id=${encodeURIComponent(stationId)}`, csrf)
    .then(d => d.cluster_list || [])
    .catch(() => []);
  stationClusterCache[stationId] = promise;
  return promise;
}

function pointInRing(lng, lat, ring) {
  let inside = false;
  for (let i = 0, j = ring.length - 1; i < ring.length; j = i++) {
    const xi = ring[i][0], yi = ring[i][1];
    const xj = ring[j][0], yj = ring[j][1];
    const intersect = ((yi > lat) !== (yj > lat)) &&
      (lng < ((xj - xi) * (lat - yi)) / ((yj - yi) || 1e-12) + xi);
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

// --- Lookup de CEP brasileiro (ViaCEP -> BrasilAPI) com cache ---
async function lookupCepInfo(cepFormatted) {
  const digits = String(cepFormatted || '').replace(/\D/g, '');
  if (digits.length !== 8 || /^0+$/.test(digits)) return null;
  if (cepCache[digits] !== undefined) return cepCache[digits];

  const promise = (async () => {
    try {
      const r = await fetch(`https://viacep.com.br/ws/${digits}/json/`);
      if (r.ok) {
        const j = await r.json();
        if (j && !j.erro) {
          return { bairro: j.bairro || '', cidade: j.localidade || '', uf: j.uf || '' };
        }
      }
    } catch (_) {}
    try {
      const r2 = await fetch(`https://brasilapi.com.br/api/cep/v1/${digits}`);
      if (r2.ok) {
        const j2 = await r2.json();
        if (j2 && (j2.city || j2.neighborhood)) {
          return { bairro: j2.neighborhood || '', cidade: j2.city || '', uf: j2.state || '' };
        }
      }
    } catch (_) {}
    return null;
  })();

  cepCache[digits] = promise;
  return promise;
}

async function lookupGeoAddress(lat, lng) {
  if (!lat || !lng) return null;
  const key = `${Number(lat).toFixed(4)},${Number(lng).toFixed(4)}`;
  if (geoCache[key] !== undefined) return geoCache[key];

  const promise = (async () => {
    try {
      const url = `https://api.bigdatacloud.net/data/reverse-geocode-client?latitude=${encodeURIComponent(lat)}&longitude=${encodeURIComponent(lng)}&localityLanguage=pt`;
      const r = await fetch(url);
      if (!r.ok) return null;
      const j = await r.json();
      const admins = (j.localityInfo && Array.isArray(j.localityInfo.administrative)) ? j.localityInfo.administrative : [];
      const muni = admins.find(a => a.adminLevel === 8 && a.name && !/regi[aã]o metropolitana/i.test(a.name));
      let cidade = (muni && muni.name) || j.city || '';
      if (/regi[aã]o metropolitana/i.test(cidade)) cidade = '';
      let bairro = j.locality || '';
      if (bairro && cidade && bairro.toLowerCase() === cidade.toLowerCase()) bairro = '';
      if (!bairro) {
        const sub = admins.find(a => a.adminLevel >= 9 && a.name && a.name.toLowerCase() !== cidade.toLowerCase());
        if (sub) bairro = sub.name;
      }
      return { bairro, cidade };
    } catch (_) {
      return null;
    }
  })();

  geoCache[key] = promise;
  return promise;
}

// --- Consultas em Lote na SPX ---
async function fetchCollectionPoolMap(brs, csrf) {
  const map = {};
  const chunkSize = 50;
  for (let i = 0; i < brs.length && !stopped; i += chunkSize) {
    const chunk = brs.slice(i, i + chunkSize);
    try {
      const data = await apiPost('/spx_delivery/admin/delivery/route/collection_pool/list/v2', {
        pageno: 1,
        count: chunk.length,
        shipment_id_list: chunk,
        min_length: -1, max_length: -1,
        min_width: -1, max_width: -1,
        min_height: -1, max_height: -1,
        min_weight: -1, max_weight: -1,
        min_any_dimension: -1, max_any_dimension: -1
      }, csrf);
      (data.list || []).forEach(item => {
        if (item.shipment_id) map[String(item.shipment_id).toUpperCase()] = item;
      });
    } catch (_) {}
  }
  return map;
}

async function fetchBuyerCepMap(brs, csrf) {
  const map = {};
  const chunkSize = 50;
  for (let i = 0; i < brs.length && !stopped; i += chunkSize) {
    const chunk = brs.slice(i, i + chunkSize);
    try {
      const data = await apiPost('/api/fleet_order/awb/shipping_label/confirm', {
        shipment_ids: chunk,
        is_combine: 1
      }, csrf);
      const allItems = [].concat(data.available_list || []).concat(data.unavailable_list || []);
      allItems.forEach(item => {
        const id = String(item.shipment_id || item.order_sn || item.source_input || '').toUpperCase();
        if (!id) return;
        const cep = formatCep(item.before_address_name) || (item.order_flow !== 2 ? formatCep(item.address_name) : '');
        if (cep) map[id] = cep;
      });
    } catch (_) {}
  }
  return map;
}

async function fetchMeasurementMap(brs, csrf) {
  const map = {};
  const chunkSize = 30;
  for (let i = 0; i < brs.length && !stopped; i += chunkSize) {
    const chunk = brs.slice(i, i + chunkSize);
    try {
      const q = encodeURIComponent(chunk.join(','));
      const data = await apiGet(`/api/fleet_order/order/detail/get_measurement_list?shipment_ids=${q}`, csrf);
      (data.list || []).forEach(item => {
        if (item.shipment_id) map[String(item.shipment_id).toUpperCase()] = item;
      });
    } catch (_) {}
  }
  return map;
}

function extractDimensions(measItem, poolItem, skuList) {
  let length = 0, width = 0, height = 0, volumeCm3 = 0, weightKg = 0, source = '-';

  if (measItem) {
    const infos = Array.isArray(measItem.measure_infos) ? measItem.measure_infos : [];
    const validDims = infos.filter(m => Number(m.length) > 0 && Number(m.width) > 0 && Number(m.height) > 0);
    const priority = name => {
      const s = String(name || '').toLowerCase();
      if (s.includes('actual asm')) return 1;
      if (s === 'asm' || s.includes('dws')) return 2;
      if (s.includes('manual') || s.includes('hub') || s.includes('station')) return 3;
      if (s.includes('seller')) return 4;
      return 5;
    };
    validDims.sort((a, b) => priority(a.scene_name) - priority(b.scene_name));
    if (validDims.length) {
      const m = validDims[0];
      length = Number(m.length) || 0;
      width = Number(m.width) || 0;
      height = Number(m.height) || 0;
      volumeCm3 = Number(m.volume) > 0 ? Number(m.volume) : (length * width * height);
      source = m.scene_name || 'Medição SPX';
    }
    const validW = infos.find(m => Number(m.weight) > 0);
    if (validW) {
      const w = Number(validW.weight);
      weightKg = w > 50 ? w / 1000 : w;
    } else if (Number(measItem.lh_actual_weight) > 0) {
      const w = Number(measItem.lh_actual_weight);
      weightKg = w > 50 ? w / 1000 : w;
    } else if (Number(measItem.chargeable_weight) > 0) {
      weightKg = Number(measItem.chargeable_weight);
    }
  }

  if (!volumeCm3 && poolItem && Number(poolItem.length) > 0 && Number(poolItem.width) > 0 && Number(poolItem.height) > 0) {
    length = Number(poolItem.length);
    width = Number(poolItem.width);
    height = Number(poolItem.height);
    volumeCm3 = length * width * height;
    source = poolItem.measure_type_name || 'Collection Pool';
  }
  if (!weightKg && poolItem && Number(poolItem.weight) > 0) {
    const w = Number(poolItem.weight);
    weightKg = w > 50 ? w / 1000 : w;
  }

  if (!volumeCm3 && Array.isArray(skuList) && skuList.length) {
    let totalVol = 0, totalW = 0;
    skuList.forEach(s => {
      const qty = Number(s.quantity || s.qty || 1);
      const l = Number(s.length) || 0;
      const w = Number(s.width) || 0;
      const h = Number(s.height) || 0;
      if (l > 0 && w > 0 && h > 0) totalVol += l * w * h * qty;
      if (Number(s.item_weight) > 0) totalW += Number(s.item_weight) * qty;
    });
    if (totalVol > 0) {
      const first = skuList[0];
      length = Number(first.length) || 0;
      width = Number(first.width) || 0;
      height = Number(first.height) || 0;
      volumeCm3 = totalVol;
      source = 'SKU';
    }
    if (!weightKg && totalW > 0) weightKg = totalW;
  }

  return { length, width, height, volumeM3: volumeCm3 / 1000000, weightKg, source };
}

function pickValid(vals) {
  for (const v of vals) {
    if (v != null && String(v).trim() !== '' && String(v).trim() !== '-' && String(v).trim().toUpperCase() !== 'N/A' && !String(v).includes('*')) {
      return String(v).trim();
    }
  }
  return '-';
}

function findByKey(obj, regex) {
  if (!obj || typeof obj !== 'object') return '';
  for (const k of Object.keys(obj)) {
    if (regex.test(k) && obj[k] != null && typeof obj[k] !== 'object') {
      const s = String(obj[k]).trim();
      if (s && s !== '-' && s.toUpperCase() !== 'N/A') return s;
    }
  }
  return '';
}

async function fetchBr(br, csrf, poolItem, measItem, awbBuyerCep) {
  const q = encodeURIComponent(br);
  const [inf, trd] = await Promise.all([
    apiGet(`/api/fleet_order/order/detail/order_info?shipment_id=${q}`, csrf),
    apiGet(`/api/fleet_order/order/detail/trade_info?shipment_id=${q}`, csrf).catch(() => ({}))
  ]);

  const bi = inf.basic_info || {};
  const fi = inf.forward_info || {};
  const buyer = trd.buyer_info || {};
  const pool = poolItem || {};

  const buyerCep = formatCep(awbBuyerCep) || formatCep(pool.zipcode) || formatCep(buyer.buyer_addr_zipcode) || '';
  let cepInfo = buyerCep ? await lookupCepInfo(buyerCep) : null;

  let bairro = pickValid([
    pool.neighborhood,
    buyer.buyer_addr_district,
    buyer.buyer_addr_town,
    cepInfo && cepInfo.bairro
  ]);
  let cidade = pickValid([
    buyer.buyer_addr_city,
    cepInfo && cepInfo.cidade
  ]);

  if ((bairro === '-' || cidade === '-') && sensitiveBlockedCount < 8) {
    const allowed = (trd.sensitive_permission && trd.sensitive_permission.click_to_view_field_list) || [];
    const canView = f => !allowed.length || allowed.indexOf(f) >= 0;
    const needed = [];
    if (bairro === '-') {
      if (canView('buyer_addr_district')) needed.push('buyer_addr_district');
      else if (canView('buyer_addr_town')) needed.push('buyer_addr_town');
    }
    if (cidade === '-' && canView('buyer_addr_city')) needed.push('buyer_addr_city');

    for (const fld of needed) {
      try {
        const d = await apiGet(`/api/fleet_order/order/detail/show_sensitive_data?shipment_id=${q}&data_field=${fld}`, csrf);
        if (d && d.data_detail) {
          sensitiveBlockedCount = 0;
          if (fld === 'buyer_addr_city') cidade = pickValid([d.data_detail]);
          else bairro = pickValid([d.data_detail]);
        }
      } catch (_) {
        sensitiveBlockedCount++;
        if (sensitiveBlockedCount >= 8) break;
      }
    }
  }

  const stCode = bi.status;
  const statusText = (stCode != null && (statusMap[stCode] || orderMap[stCode])) || (stCode != null ? `Status ${stCode}` : '-');

  const rawSize = bi.size_type != null ? bi.size_type : inf.size_type;
  const mappedSize = (rawSize != null && sizeTypeMap && sizeTypeMap[rawSize])
    ? sizeTypeMap[rawSize]
    : pickValid([bi.size_type_name, bi.size_type_desc, bi.size_type__desc, rawSize, bi.bulky_type__desc]);

  let clusterVal = pickValid([
    pool.cluster_name, pool.cluster,
    fi.cluster_name, fi.cluster, fi.forward_driver_zone_name, fi.driver_zone_name, fi.zone_name,
    bi.cluster_name, bi.cluster, bi.driver_zone_name,
    findByKey(fi, /cluster|zone_name/i),
    findByKey(bi, /cluster|zone_name/i)
  ]);

  const lat = Number(buyer.buyer_geo_lat || 0);
  const lng = Number(buyer.buyer_geo_lng || 0);
  const destStationId = bi.station_id || bi.current_station_id ||
    (bi.update_order_path && bi.update_order_path.length ? bi.update_order_path[bi.update_order_path.length - 1].station_id : 0) ||
    (bi.origin_order_path && bi.origin_order_path.length ? bi.origin_order_path[bi.origin_order_path.length - 1].station_id : 0);

  if (clusterVal === '-' && lat && lng && destStationId) {
    const clusters = await getStationClusters(destStationId, csrf);
    const geoCluster = matchClusterByGeo(lat, lng, clusters);
    if (geoCluster) clusterVal = geoCluster;
  }

  if ((bairro === '-' || cidade === '-') && lat && lng) {
    const geoAddr = await lookupGeoAddress(lat, lng);
    if (geoAddr) {
      if (bairro === '-' && geoAddr.bairro) bairro = geoAddr.bairro;
      if (cidade === '-' && geoAddr.cidade) cidade = geoAddr.cidade;
    }
  }

  if (clusterVal === '-' || bairro === '-' || cidade === '-') {
    try {
      const atData = await apiPost('/spx_delivery/admin/assignment/assignment_task/search/v2', {
        shipment_id: br, pageno: 1, count: 5, search_type: 0
      }, csrf);
      const atList = atData.list || [];
      for (const at of atList) {
        if (clusterVal === '-') {
          const c = pickValid([at.cluster, at.cluster_name, at.zone_name]);
          if (c !== '-') clusterVal = c;
        }
        if (cidade === '-' && at.city) cidade = pickValid([at.city]);
        if (bairro === '-' && at.neighborhood) bairro = pickValid([at.neighborhood]);
        if (clusterVal !== '-' && cidade !== '-' && bairro !== '-') break;
      }
    } catch (_) {}
  }

  const dims = extractDimensions(measItem, pool, trd.sku_list);

  return {
    br,
    status: statusText,
    cep: buyerCep || '-',
    sizeType: mappedSize,
    cluster: clusterVal,
    bairro,
    cidade,
    destHub: pickValid([fi.dest_site_name, pool.station_name, bi.station_name, bi.current_station_name]),
    destStationId: destStationId || 0,
    lat,
    lng,
    length: dims.length,
    width: dims.width,
    height: dims.height,
    volumeM3: dims.volumeM3,
    weightKg: dims.weightKg,
    measSource: dims.source
  };
}

// --- Motor Quantitativo & Share por Região (Cluster / Bairro / Cidade) ---
function buildGeoSummary(level) {
  const validRows = results.filter(r => !r.isError);
  const totalLotVolQty = validRows.filter(r => VOLUMINOUS_TYPES.has(r.sizeType)).length;
  const totalLotVolM3 = validRows.reduce((s, r) => s + (VOLUMINOUS_TYPES.has(r.sizeType) ? (Number(r.volumeM3) || 0) : 0), 0);
  const centerMap = getClusterCenterMap();
  const byKey = {};

  validRows.forEach(r => {
    const cleanCity = (r.cidade && r.cidade !== '-' && !/regi[aã]o metropolitana/i.test(r.cidade)) ? r.cidade : '';
    let key, sub;
    if (level === 'bairro') {
      const b = r.bairro && r.bairro !== '-' ? r.bairro : '(Sem Bairro)';
      key = cleanCity ? `${b} (${cleanCity})` : b;
      sub = r.cluster && r.cluster !== '-' ? r.cluster : '';
    } else if (level === 'cidade') {
      key = cleanCity || (r.cidade && r.cidade !== '-' ? r.cidade : '(Sem Cidade)');
      sub = r.cluster && r.cluster !== '-' ? r.cluster : '';
    } else {
      key = r.cluster && r.cluster !== '-' ? r.cluster : '(Sem Cluster)';
      sub = cleanCity;
    }

    if (!byKey[key]) {
      byKey[key] = {
        key,
        subs: new Set(),
        clusters: new Set(),
        total: 0,
        smallMed: 0,
        large: 0,
        quasiBulky: 0,
        bulky: 0,
        outStd: 0,
        voluminous: 0,
        voluminousM3: 0,
        voluminousKg: 0,
        volumeM3: 0,
        weightKg: 0,
        distSum: 0,
        distCnt: 0,
        latSum: 0,
        lngSum: 0,
        geoCnt: 0
      };
    }
    const g = byKey[key];
    if (sub) g.subs.add(sub);
    if (r.cluster && r.cluster !== '-') g.clusters.add(r.cluster);
    g.total++;

    const isVol = VOLUMINOUS_TYPES.has(r.sizeType);
    if (r.sizeType === 'Large') g.large++;
    else if (r.sizeType === 'Quasi Bulky') g.quasiBulky++;
    else if (r.sizeType === 'Bulky') g.bulky++;
    else if (r.sizeType === 'Out of Standard') g.outStd++;
    else g.smallMed++;

    const vol = Number(r.volumeM3) || 0;
    const wt = Number(r.weightKg) || 0;
    g.volumeM3 += vol;
    g.weightKg += wt;
    if (isVol) {
      g.voluminous++;
      g.voluminousM3 += vol;
      g.voluminousKg += wt;
    }

    let pLat = Number(r.lat || 0), pLng = Number(r.lng || 0);
    if (currentHubInfo.lat && currentHubInfo.lng && pLat && pLng) {
      if (haversineKm(currentHubInfo.lat, currentHubInfo.lng, pLat, pLng) > 150) {
        pLat = 0; pLng = 0;
      }
    }
    if ((!pLat || !pLng) && r.cluster && centerMap[r.cluster]) {
      pLat = centerMap[r.cluster].lat;
      pLng = centerMap[r.cluster].lng;
    }
    if (pLat && pLng) {
      g.latSum += pLat;
      g.lngSum += pLng;
      g.geoCnt++;
      if (currentHubInfo.lat && currentHubInfo.lng) {
        g.distSum += haversineKm(currentHubInfo.lat, currentHubInfo.lng, pLat, pLng);
        g.distCnt++;
      }
    }
  });

  const list = Object.values(byKey).map(g => {
    const shareQty = totalLotVolQty > 0 ? (g.voluminous / totalLotVolQty) * 100 : 0;
    const shareVolM3 = totalLotVolM3 > 0 ? (g.voluminousM3 / totalLotVolM3) * 100 : 0;
    const volRate = g.total > 0 ? (g.voluminous / g.total) * 100 : 0;
    const avgDistKm = g.distCnt > 0 ? g.distSum / g.distCnt : 0;
    return {
      ...g,
      subStr: Array.from(g.subs).sort().slice(0, 3).join(', ') + (g.subs.size > 3 ? ` (+${g.subs.size - 3})` : '') || '-',
      primaryCluster: Array.from(g.clusters)[0] || '',
      shareQty,
      shareVolM3,
      volRate,
      avgDistKm,
      avgVolKg: g.voluminous > 0 ? g.voluminousKg / g.voluminous : 0,
      avgVolLiters: g.voluminous > 0 ? (g.voluminousM3 * 1000) / g.voluminous : 0,
      centerLat: g.geoCnt > 0 ? g.latSum / g.geoCnt : 0,
      centerLng: g.geoCnt > 0 ? g.lngSum / g.geoCnt : 0
    };
  });

  const sortMode = clusterSortEl.value;
  list.sort((a, b) => {
    if (sortMode === 'shareVol') return b.shareVolM3 - a.shareVolM3 || b.shareQty - a.shareQty;
    if (sortMode === 'bulky') return b.bulky - a.bulky || b.voluminous - a.voluminous;
    if (sortMode === 'volRate') return b.volRate - a.volRate || b.voluminous - a.voluminous;
    if (sortMode === 'weight') return b.voluminousKg - a.voluminousKg || b.voluminous - a.voluminous;
    if (sortMode === 'total') return b.total - a.total;
    if (sortMode === 'dist') return b.avgDistKm - a.avgDistKm;
    if (sortMode === 'name') return a.key.localeCompare(b.key);
    return b.voluminous - a.voluminous || b.shareVolM3 - a.shareVolM3;
  });

  return { list, totalLotVolQty, totalLotVolM3 };
}

function buildExecutiveSummaryText() {
  const validRows = results.filter(r => !r.isError);
  if (!validRows.length) return '';
  const clAll = buildGeoSummary('cluster');
  const brAll = buildGeoSummary('bairro');
  const ctAll = buildGeoSummary('cidade');

  const topCl = [...clAll.list].sort((a, b) => b.voluminous - a.voluminous || b.shareVolM3 - a.shareVolM3);
  const topBr = [...brAll.list].sort((a, b) => b.voluminous - a.voluminous || b.shareVolM3 - a.shareVolM3);
  const topCt = [...ctAll.list].sort((a, b) => b.voluminous - a.voluminous || b.shareVolM3 - a.shareVolM3);

  const totalVol = validRows.reduce((s, r) => s + (Number(r.volumeM3) || 0), 0);
  const totalW = validRows.reduce((s, r) => s + (Number(r.weightKg) || 0), 0);
  const cntSize = sz => validRows.filter(r => r.sizeType === sz).length;

  let accPct = 0;
  const curvaA = [];
  for (const c of topCl) {
    if (c.voluminous === 0) break;
    curvaA.push(c);
    accPct += c.shareQty;
    if (accPct >= 50 || curvaA.length >= 6) break;
  }

  const lines = [
    `RESUMO QUANTITATIVO DE VOLUMOSOS (${currentHubInfo.name || 'SPX'})`,
    `Total BRs: ${validRows.length} | Volumosos: ${clAll.totalLotVolQty} (${fmtNum((clAll.totalLotVolQty / validRows.length) * 100, 1)}%)`,
    `Breakdown: Bulky ${cntSize('Bulky')} | Quasi Bulky ${cntSize('Quasi Bulky')} | Large ${cntSize('Large')} | Out of Std ${cntSize('Out of Standard')} | XS/S/M ${validRows.length - clAll.totalLotVolQty}`,
    `Cubagem Total: ${fmtNum(totalVol, 3)} m³ (Volumosos: ${fmtNum(clAll.totalLotVolM3, 3)} m³) | Peso Total: ${fmtNum(totalW, 1)} kg`,
    ``,
    `MAIOR SHARE QUANTITATIVO DE VOLUMOSOS:`,
    `- Top Cluster: ${topCl[0] ? `${topCl[0].key} -> ${topCl[0].voluminous} vol. (${fmtNum(topCl[0].shareQty, 1)}% qtd | ${fmtNum(topCl[0].shareVolM3, 1)}% m³ | B:${topCl[0].bulky} QB:${topCl[0].quasiBulky} L:${topCl[0].large})` : '-'}`,
    `- Top Bairro: ${topBr[0] ? `${topBr[0].key} -> ${topBr[0].voluminous} vol. (${fmtNum(topBr[0].shareQty, 1)}% qtd | ${fmtNum(topBr[0].shareVolM3, 1)}% m³)` : '-'}`,
    `- Top Cidade: ${topCt[0] ? `${topCt[0].key} -> ${topCt[0].voluminous} vol. (${fmtNum(topCt[0].shareQty, 1)}% qtd | ${fmtNum(topCt[0].shareVolM3, 1)}% m³)` : '-'}`,
    ``,
    `CURVA A (${curvaA.length} clusters concentram ${fmtNum(accPct, 1)}% de todos os volumosos):`,
    ...curvaA.map((c, i) => `${i + 1}. ${c.key}: ${c.voluminous} vol. (${fmtNum(c.shareQty, 1)}%) | B:${c.bulky} QB:${c.quasiBulky} L:${c.large} | ${fmtNum(c.voluminousM3, 2)} m³ | ${fmtNum(c.voluminousKg, 0)} kg`),
    ``,
    `TOP 5 BAIRROS POR VOLUMOSOS:`,
    ...topBr.slice(0, 5).map((b, i) => `${i + 1}. ${b.key}: ${b.voluminous} vol. (${fmtNum(b.shareQty, 1)}%) | ${fmtNum(b.voluminousM3, 2)} m³`)
  ];
  return lines.join('\n');
}

// --- Renderização Principal ---
function sizePillClass(st) {
  if (st === 'Bulky' || st === 'Out of Standard') return 'pill-bulky';
  if (st === 'Quasi Bulky') return 'pill-quasi';
  if (st === 'Large') return 'pill-large';
  return 'pill-norm';
}

function getFilteredResults() {
  const q = filterSearch.value.trim().toLowerCase();
  const sz = filterSize.value;
  return results.filter(r => {
    if (sz === 'VOLUMOSOS' && !VOLUMINOUS_TYPES.has(r.sizeType)) return false;
    if (sz !== 'ALL' && sz !== 'VOLUMOSOS' && r.sizeType !== sz) return false;
    if (q) {
      const hay = `${r.br} ${r.status} ${r.cep} ${r.cluster} ${r.bairro} ${r.cidade} ${r.destHub}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });
}

function renderRadarExecutive() {
  const validRows = results.filter(r => !r.isError);
  if (!validRows.length) {
    radarParetoSub.textContent = 'Consulte um lote de BRs para identificar os clusters, bairros e cidades com maior volume e share de volumosos.';
    radarPodium.innerHTML = '';
    radarDiag.innerHTML = '';
    btnCopyExec.disabled = true;
    btnOpenMapTop.disabled = true;
    kpiTopCluster.textContent = '-';
    kpiTopClusterSub.textContent = 'Aguardando consulta';
    return;
  }

  const clAll = buildGeoSummary('cluster');
  const brAll = buildGeoSummary('bairro');
  const ctAll = buildGeoSummary('cidade');

  const topClList = [...clAll.list].sort((a, b) => b.voluminous - a.voluminous || b.shareVolM3 - a.shareVolM3);
  const topBrList = [...brAll.list].sort((a, b) => b.voluminous - a.voluminous || b.shareVolM3 - a.shareVolM3);
  const topCtList = [...ctAll.list].sort((a, b) => b.voluminous - a.voluminous || b.shareVolM3 - a.shareVolM3);

  const topCl = topClList[0];
  const topBr = topBrList[0];
  const topCt = topCtList[0];

  kpiTopCluster.textContent = topCl ? topCl.key : '-';
  kpiTopClusterSub.textContent = topCl
    ? `${topCl.voluminous} vol. (${fmtNum(topCl.shareQty, 1)}% qtd) • ${fmtNum(topCl.voluminousM3, 2)} m³ (${fmtNum(topCl.shareVolM3, 1)}%)`
    : '-';

  const top3QtyShare = topClList.slice(0, 3).reduce((s, x) => s + x.shareQty, 0);
  const top5QtyShare = topClList.slice(0, 5).reduce((s, x) => s + x.shareQty, 0);
  const top5Qty = topClList.slice(0, 5).reduce((s, x) => s + x.voluminous, 0);
  radarParetoSub.innerHTML = `Concentração: os <b>Top 3 Clusters</b> reúnem <b>${fmtNum(top3QtyShare, 1)}%</b> e os <b>Top 5</b> reúnem <b>${fmtNum(top5QtyShare, 1)}%</b> (${top5Qty} de ${clAll.totalLotVolQty} volumosos do lote).`;

  radarPodium.innerHTML = [
    {
      lbl: 'Maior Share Volumoso — Cluster',
      item: topCl,
      extra: topCl ? `Bulky: ${topCl.bulky} • Quasi Bulky: ${topCl.quasiBulky} • Large: ${topCl.large}${topCl.avgDistKm ? ` • Dist. Hub: ${fmtNum(topCl.avgDistKm, 1)} km` : ''}` : ''
    },
    {
      lbl: 'Maior Share Volumoso — Bairro',
      item: topBr,
      extra: topBr ? `Cluster: ${topBr.subStr} • Bulky: ${topBr.bulky} • QB: ${topBr.quasiBulky} • Large: ${topBr.large}` : ''
    },
    {
      lbl: 'Maior Share Volumoso — Cidade',
      item: topCt,
      extra: topCt ? `Taxa interna: ${fmtNum(topCt.volRate, 1)}% (${topCt.voluminous}/${topCt.total} BRs) • Peso vol.: ${fmtNum(topCt.voluminousKg, 0)} kg` : ''
    }
  ].map(p => {
    if (!p.item) return '';
    return `<div class="podium-card">
      <div class="podium-lbl">${escHtml(p.lbl)}</div>
      <div class="podium-name">${escHtml(p.item.key)}</div>
      <div class="podium-meta">${p.item.voluminous} vol. &bull; Share Qtd: ${fmtNum(p.item.shareQty, 1)}% &bull; Share m³: ${fmtNum(p.item.shareVolM3, 1)}% (${fmtNum(p.item.voluminousM3, 2)} m³)</div>
      <div class="podium-extra">${escHtml(p.extra)}</div>
    </div>`;
  }).join('');

  // Curva A (até ~50% dos volumosos)
  let acc = 0;
  const curvaA = [];
  for (const c of topClList) {
    if (c.voluminous === 0) break;
    curvaA.push(c);
    acc += c.shareQty;
    if (acc >= 50 || curvaA.length >= 6) break;
  }

  // Breakdown por Size Type + líder de Bulky
  const cBulky = validRows.filter(r => r.sizeType === 'Bulky').length;
  const cQB = validRows.filter(r => r.sizeType === 'Quasi Bulky').length;
  const cLarge = validRows.filter(r => r.sizeType === 'Large').length;
  const cOoS = validRows.filter(r => r.sizeType === 'Out of Standard').length;
  const topBulkyCl = [...clAll.list].sort((a, b) => b.bulky - a.bulky || b.voluminousM3 - a.voluminousM3)[0];

  // Regiões mais pesadas / maior cubagem média por volumoso (com pelo menos 3 volumosos)
  const heavyCl = [...clAll.list]
    .filter(x => x.voluminous >= 3)
    .sort((a, b) => b.avgVolLiters - a.avgVolLiters)
    .slice(0, 4);

  radarDiag.innerHTML = `
    <div class="diag-box a">
      <strong>Curva A — Clusters que Puxam ${fmtNum(acc, 1)}% dos Volumosos (${curvaA.length} clusters)</strong><br/>
      ${curvaA.map(x => `<b>${escHtml(x.key)}</b>: ${x.voluminous} vol. (${fmtNum(x.shareQty, 1)}%)`).join(' &bull; ') || 'Sem volumosos.'}
    </div>
    <div class="diag-box b">
      <strong>Quantitativo por Tipo de Tamanho no Lote</strong><br/>
      Bulky: <b>${cBulky}</b> &bull; Quasi Bulky: <b>${cQB}</b> &bull; Large: <b>${cLarge}</b> &bull; Out of Std: <b>${cOoS}</b> &bull; XS/S/M: <b>${validRows.length - clAll.totalLotVolQty}</b><br/>
      Maior foco de <b>Bulky</b>: ${topBulkyCl && topBulkyCl.bulky ? `<b>${escHtml(topBulkyCl.key)}</b> (${topBulkyCl.bulky} pacotes Bulky)` : '-'}
    </div>
    <div class="diag-box c">
      <strong>Onde os Volumosos São Fisicamente Maiores (Média por Pacote)</strong><br/>
      ${heavyCl.length ? heavyCl.map(x => `<b>${escHtml(x.key)}</b> (${fmtNum(x.avgVolLiters, 0)} L / ${fmtNum(x.avgVolKg, 1)} kg méd.)`).join(' &bull; ') : 'Aguardando mais volumosos por cluster.'}
    </div>
  `;

  btnCopyExec.disabled = false;
  btnOpenMapTop.disabled = !topCl;
  btnOpenMapTop.dataset.cluster = topCl ? topCl.key : '';
}

function renderTop10Ofensores() {
  const validRows = results.filter(r => !r.isError);
  if (!validRows.length) {
    top10Card.style.display = 'none';
    top10Grid.innerHTML = '';
    return;
  }
  const geo = buildGeoSummary(activeGeoLevel);
  const top10 = [...geo.list]
    .filter(x => x.voluminous > 0)
    .sort((a, b) => b.voluminous - a.voluminous || b.shareVolM3 - a.shareVolM3)
    .slice(0, 10);

  if (!top10.length) {
    top10Card.style.display = 'none';
    top10Grid.innerHTML = '';
    return;
  }

  const lvlLabel = activeGeoLevel === 'bairro' ? 'Bairros' : (activeGeoLevel === 'cidade' ? 'Cidades' : 'Clusters');
  const sumQty = top10.reduce((s, x) => s + x.voluminous, 0);
  const sumShareQty = top10.reduce((s, x) => s + x.shareQty, 0);
  const sumShareM3 = top10.reduce((s, x) => s + x.shareVolM3, 0);

  top10Card.style.display = 'block';
  top10Title.textContent = `Top 10 Ofensores de Volumosos (${lvlLabel})`;
  top10Sub.textContent = `Juntos somam ${sumQty} volumosos (${fmtNum(sumShareQty, 1)}% da qtd • ${fmtNum(sumShareM3, 1)}% da cubagem)`;

  top10Grid.innerHTML = top10.map((c, idx) => {
    const rankBg = idx === 0 ? '#dc2626' : (idx < 3 ? '#ea580c' : '#334155');
    return `<div style="border:1px solid #e2e8f0;border-radius:10px;padding:10px 12px;background:#f8fafc;display:flex;flex-direction:column;gap:4px;">
      <div style="display:flex;align-items:center;justify-content:space-between;gap:6px;">
        <div style="display:flex;align-items:center;gap:6px;min-width:0;">
          <span style="background:${rankBg};color:#fff;font-size:11px;font-weight:800;padding:2px 7px;border-radius:6px;flex-shrink:0;">#${idx + 1}</span>
          <b style="font-size:12.5px;color:#0f172a;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;" title="${escHtml(c.key)}">${escHtml(c.key)}</b>
        </div>
        <button class="btn-sec btn-xs" data-t10-cl="${escHtml(activeGeoLevel === 'cluster' ? c.key : c.primaryCluster)}" data-t10-lat="${c.centerLat}" data-t10-lng="${c.centerLng}">Mapa</button>
      </div>
      <div style="font-size:12px;color:#b91c1c;font-weight:700;">
        ${c.voluminous} vol. (${fmtNum(c.shareQty, 1)}% qtd) &bull; ${fmtNum(c.voluminousM3, 2)} m³ (${fmtNum(c.shareVolM3, 1)}%)
      </div>
      <div style="font-size:11px;color:#475569;">
        B: <b>${c.bulky}</b> &bull; QB: <b>${c.quasiBulky}</b> &bull; L: <b>${c.large}</b> &bull; Peso: <b>${fmtNum(c.voluminousKg, 0)} kg</b>${c.avgDistKm ? ` &bull; ${fmtNum(c.avgDistKm, 1)} km` : ''}
      </div>
    </div>`;
  }).join('');

  top10Grid.querySelectorAll('[data-t10-cl]').forEach(btn => {
    btn.addEventListener('click', () => {
      focusRegionOnMap(btn.dataset.t10Cl, Number(btn.dataset.t10Lat || 0), Number(btn.dataset.t10Lng || 0));
    });
  });
}

btnCopyTop10.addEventListener('click', async () => {
  const geo = buildGeoSummary(activeGeoLevel);
  const top10 = [...geo.list]
    .filter(x => x.voluminous > 0)
    .sort((a, b) => b.voluminous - a.voluminous || b.shareVolM3 - a.shareVolM3)
    .slice(0, 10);
  if (!top10.length) return;
  const lvlLabel = activeGeoLevel === 'bairro' ? 'BAIRROS' : (activeGeoLevel === 'cidade' ? 'CIDADES' : 'CLUSTERS');
  const lines = [
    `TOP 10 OFENSORES DE VOLUMOSOS POR ${lvlLabel} (${currentHubInfo.name || 'SPX'})`,
    ...top10.map((c, i) => `#${i + 1} ${c.key}: ${c.voluminous} vol. (${fmtNum(c.shareQty, 1)}% qtd | ${fmtNum(c.shareVolM3, 1)}% m³) | B:${c.bulky} QB:${c.quasiBulky} L:${c.large} | ${fmtNum(c.voluminousM3, 2)} m³ | ${fmtNum(c.voluminousKg, 0)} kg`)
  ];
  await navigator.clipboard.writeText(lines.join('\n'));
  statusLine.textContent = `Top 10 Ofensores (${lvlLabel}) copiado!`;
});

function renderAll() {
  const validRows = results.filter(r => !r.isError);
  const geo = buildGeoSummary(activeGeoLevel);
  const clAll = buildGeoSummary('cluster');
  const ctAll = buildGeoSummary('cidade');
  const filtered = getFilteredResults();
  renderTop10Ofensores();

  const totalVol = validRows.reduce((s, r) => s + (Number(r.volumeM3) || 0), 0);
  const totalVolBulky = validRows.reduce((s, r) => s + (VOLUMINOUS_TYPES.has(r.sizeType) ? (Number(r.volumeM3) || 0) : 0), 0);
  const totalW = validRows.reduce((s, r) => s + (Number(r.weightKg) || 0), 0);
  const totalWBulky = validRows.reduce((s, r) => s + (VOLUMINOUS_TYPES.has(r.sizeType) ? (Number(r.weightKg) || 0) : 0), 0);
  const totalBulky = validRows.filter(r => VOLUMINOUS_TYPES.has(r.sizeType)).length;
  const cB = validRows.filter(r => r.sizeType === 'Bulky').length;
  const cQB = validRows.filter(r => r.sizeType === 'Quasi Bulky').length;
  const cL = validRows.filter(r => r.sizeType === 'Large').length;

  kpiTotal.textContent = validRows.length.toLocaleString('pt-BR');
  kpiClusters.textContent = `${clAll.list.length} cluster(s) • ${ctAll.list.length} cidade(s)`;
  kpiBulky.textContent = totalBulky.toLocaleString('pt-BR');
  kpiBulkyPct.textContent = validRows.length
    ? `${fmtNum((totalBulky / validRows.length) * 100, 1)}% do lote • B:${cB} QB:${cQB} L:${cL}`
    : '0% do lote';
  kpiVol.textContent = `${fmtNum(totalVol, 3)} m³`;
  kpiVolBulkySub.textContent = totalVol > 0
    ? `Volumosos: ${fmtNum(totalVolBulky, 3)} m³ (${fmtNum((totalVolBulky / totalVol) * 100, 1)}%)`
    : 'Volumosos: 0,000 m³';
  kpiWeightVal.textContent = `${fmtNum(totalW, 1)} kg`;
  kpiWeightSub.textContent = totalBulky > 0
    ? `Peso vol.: ${fmtNum(totalWBulky, 1)} kg (${fmtNum(totalWBulky / totalBulky, 1)} kg/vol.)`
    : 'Peso volumosos: 0,0 kg';

  cntBrs.textContent = results.length;
  cntClusters.textContent = clAll.list.length;

  btnCsv.disabled = results.length === 0;
  btnCopy.disabled = results.length === 0;
  btnClusterCsv.disabled = geo.list.length === 0;
  btnClusterCopy.disabled = geo.list.length === 0;

  renderRadarExecutive();

  // Tabela BRs
  if (!filtered.length) {
    tblBody.innerHTML = '<tr><td colspan="14" class="empty-msg">Nenhum BR encontrado para este filtro.</td></tr>';
  } else {
    const frag = document.createDocumentFragment();
    filtered.forEach(r => {
      const tr = document.createElement('tr');
      const cells = [
        { v: r.br },
        { v: r.status, cls: r.isError ? 'err' : '' },
        { v: r.cep },
        { v: r.sizeType, pill: sizePillClass(r.sizeType) },
        { v: r.cluster },
        { v: r.bairro },
        { v: r.cidade },
        { v: r.destHub },
        { v: r.weightKg ? fmtNum(r.weightKg, 2) : '-', cls: 'num' },
        { v: r.volumeM3 ? fmtNum(r.volumeM3, 4) : '-', cls: 'num' },
        { v: r.length ? fmtNum(r.length, 1) : '-', cls: 'num' },
        { v: r.width ? fmtNum(r.width, 1) : '-', cls: 'num' },
        { v: r.height ? fmtNum(r.height, 1) : '-', cls: 'num' },
        { v: r.measSource || '-' }
      ];
      cells.forEach(c => {
        const td = document.createElement('td');
        if (c.cls) td.className = c.cls;
        if (c.pill && c.v && c.v !== '-') {
          const sp = document.createElement('span');
          sp.className = `pill ${c.pill}`;
          sp.textContent = c.v;
          td.appendChild(sp);
        } else {
          td.textContent = c.v;
        }
        tr.appendChild(td);
      });
      frag.appendChild(tr);
    });
    tblBody.innerHTML = '';
    tblBody.appendChild(frag);
  }

  // Tabela Ranking Quantitativo (Cluster / Bairro / Cidade)
  geoColTitle.textContent = activeGeoLevel === 'bairro' ? 'Bairro (Cidade)' : (activeGeoLevel === 'cidade' ? 'Cidade' : 'Cluster');
  geoSubTitle.textContent = activeGeoLevel === 'cluster' ? 'Cidade(s)' : 'Cluster(s)';

  const rq = radarSearch.value.trim().toLowerCase();
  const geoFiltered = rq
    ? geo.list.filter(c => `${c.key} ${c.subStr}`.toLowerCase().includes(rq))
    : geo.list;

  if (!geoFiltered.length) {
    clusterBody.innerHTML = '<tr><td colspan="16" class="empty-msg">Nenhuma região encontrada para este filtro.</td></tr>';
  } else {
    const frag = document.createDocumentFragment();
    geoFiltered.forEach(c => {
      const tr = document.createElement('tr');
      const makeShareHtml = (pct, cls) => {
        const w = Math.max(0, Math.min(100, pct));
        return `<div class="bar-cell"><div class="bar-track"><div class="bar-fill ${cls}" style="width:${w.toFixed(1)}%"></div></div><span>${fmtNum(pct, 1)}%</span></div>`;
      };
      tr.innerHTML = `
        <td><b>${escHtml(c.key)}</b></td>
        <td>${escHtml(c.subStr)}</td>
        <td class="num">${c.total}</td>
        <td class="num"><b>${c.voluminous}</b></td>
        <td class="num" style="color:${c.bulky ? '#b91c1c' : '#94a3b8'};font-weight:${c.bulky ? '700' : '400'};">${c.bulky}</td>
        <td class="num" style="color:${c.quasiBulky ? '#c2410c' : '#94a3b8'};font-weight:${c.quasiBulky ? '700' : '400'};">${c.quasiBulky}</td>
        <td class="num" style="color:${c.large ? '#b45309' : '#94a3b8'};">${c.large}</td>
        <td class="num">${c.outStd}</td>
        <td class="num" style="color:#64748b;">${c.smallMed}</td>
        <td class="num">${makeShareHtml(c.shareQty, '')}</td>
        <td class="num">${makeShareHtml(c.shareVolM3, 'teal')}</td>
        <td class="num">${fmtNum(c.volRate, 1)}%</td>
        <td class="num"><b>${fmtNum(c.voluminousM3, 3)}</b></td>
        <td class="num">${fmtNum(c.voluminousKg, 1)}</td>
        <td class="num">${c.avgDistKm ? fmtNum(c.avgDistKm, 1) : '-'}</td>
        <td><button class="btn-sec btn-xs" data-focus-cl="${escHtml(activeGeoLevel === 'cluster' ? c.key : c.primaryCluster)}" data-focus-lat="${c.centerLat}" data-focus-lng="${c.centerLng}">Mapa</button></td>
      `;
      frag.appendChild(tr);
    });
    clusterBody.innerHTML = '';
    clusterBody.appendChild(frag);
    clusterBody.querySelectorAll('[data-focus-cl]').forEach(btn => {
      btn.addEventListener('click', () => {
        focusRegionOnMap(btn.dataset.focusCl, Number(btn.dataset.focusLat || 0), Number(btn.dataset.focusLng || 0));
      });
    });
  }

  if (document.getElementById('pane-map').classList.contains('active')) {
    requestMapDraw();
    if (selectedMapCluster) renderMapSideInspector(selectedMapCluster);
  }
}

function renderRoutes() {
  if (!routeBody) return;
  if (btnRouteCsv) btnRouteCsv.disabled = routeSummary.length === 0;
  if (btnRouteCopy) btnRouteCopy.disabled = routeSummary.length === 0;
  if (!routeSummary.length) {
    routeBody.innerHTML = '<tr><td colspan="11" class="empty-msg">Clique em "Carregar Custos &amp; Rotas Recentes" para puxar os dados do Calculation Pool do seu Hub.</td></tr>';
    return;
  }
  const frag = document.createDocumentFragment();
  routeSummary.forEach(r => {
    const tr = document.createElement('tr');
    const cols = [
      { v: r.cluster },
      { v: r.routes, cls: 'num' },
      { v: r.vehiclesStr },
      { v: r.orders, cls: 'num' },
      { v: r.stops, cls: 'num' },
      { v: fmtNum(r.distKm, 1), cls: 'num' },
      { v: fmtNum(r.kmPerStop, 2), cls: 'num' },
      { v: fmtNum(r.volM3, 3), cls: 'num' },
      { v: fmtNum(r.cost, 2), cls: 'num' },
      { v: fmtNum(r.costPerOrder, 2), cls: 'num' },
      { v: r.volM3 > 0 ? fmtNum(r.costPerM3, 2) : '-', cls: 'num' }
    ];
    cols.forEach(col => {
      const td = document.createElement('td');
      if (col.cls) td.className = col.cls;
      td.textContent = col.v;
      tr.appendChild(td);
    });
    frag.appendChild(tr);
  });
  routeBody.innerHTML = '';
  routeBody.appendChild(frag);
}

// =========================================================================
// MOTOR DE MAPA INTERATIVO (ARCGIS / OSM SEM API KEY + POLÍGONOS GEOJSON)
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
  hoverCluster: '',
  drawPending: false
};

const tileCache = new Map();

function buildTileUrl(style, z, x, y) {
  if (style === 'osm') {
    return `https://tile.openstreetmap.org/${z}/${x}/${y}.png`;
  }
  if (style === 'arcgis_gray') {
    return `https://server.arcgisonline.com/ArcGIS/rest/services/Canvas/World_Light_Gray_Base/MapServer/tile/${z}/${y}/${x}`;
  }
  if (style === 'arcgis_sat') {
    return `https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/${z}/${y}/${x}`;
  }
  return `https://server.arcgisonline.com/ArcGIS/rest/services/World_Street_Map/MapServer/tile/${z}/${y}/${x}`;
}

function latLngToWorld(lat, lng, zoom) {
  const scale = 256 * Math.pow(2, zoom);
  const x = ((lng + 180) / 360) * scale;
  const sinLat = Math.sin((lat * Math.PI) / 180);
  const clamped = Math.max(-0.9999, Math.min(0.9999, sinLat));
  const y = (0.5 - Math.log((1 + clamped) / (1 - clamped)) / (4 * Math.PI)) * scale;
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

function screenToLatLng(sx, sy) {
  const w = mapCanvas.clientWidth || 800;
  const h = mapCanvas.clientHeight || 600;
  const c = latLngToWorld(mapState.centerLat, mapState.centerLng, mapState.zoom);
  return worldToLatLng(c.x + (sx - w / 2), c.y + (sy - h / 2), mapState.zoom);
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
  img.onerror = () => { rec.loaded = false; };
  tileCache.set(key, rec);
  return rec;
}

function heatColor(ratio) {
  const t = Math.max(0, Math.min(1, ratio));
  let r, g, b;
  if (t < 0.5) {
    const u = t * 2;
    r = Math.round(254 + (251 - 254) * u);
    g = Math.round(240 + (146 - 240) * u);
    b = Math.round(138 + (60 - 138) * u);
  } else {
    const u = (t - 0.5) * 2;
    r = Math.round(251 + (220 - 251) * u);
    g = Math.round(146 + (38 - 146) * u);
    b = Math.round(60 + (38 - 60) * u);
  }
  const alpha = 0.34 + t * 0.44;
  return {
    fill: `rgba(${r},${g},${b},${alpha.toFixed(2)})`,
    stroke: `rgb(${Math.max(0, r - 50)},${Math.max(0, g - 35)},${Math.max(0, b - 25)})`
  };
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
  requestAnimationFrame(() => {
    mapState.drawPending = false;
    drawMap();
  });
}

function fitMapToBounds(minLat, maxLat, minLng, maxLng) {
  const w = Math.max(300, mapStage.clientWidth || 800);
  const h = Math.max(300, mapStage.clientHeight || 600);
  mapState.centerLat = (minLat + maxLat) / 2;
  mapState.centerLng = (minLng + maxLng) / 2;
  const padW = w * 0.82;
  const padH = h * 0.82;
  const p1 = latLngToWorld(maxLat, minLng, 0);
  const p2 = latLngToWorld(minLat, maxLng, 0);
  const dx = Math.max(1e-6, Math.abs(p2.x - p1.x));
  const dy = Math.max(1e-6, Math.abs(p2.y - p1.y));
  const zX = Math.log2(padW / dx);
  const zY = Math.log2(padH / dy);
  mapState.zoom = Math.max(9.2, Math.min(15.2, Math.min(zX, zY)));
  mapState.initialized = true;
  requestMapDraw();
}

function fitMapToBatch() {
  const pts = [];
  const clStats = buildGeoSummary('cluster').list;
  const volSet = new Set(clStats.filter(c => c.voluminous > 0).map(c => c.key));
  const hubLat = currentHubInfo.lat;
  const hubLng = currentHubInfo.lng;

  // 1. Prioriza centróides dos Clusters com volumosos (dentro de 95 km do Hub para evitar outliers)
  if (activeHubClusters.length && volSet.size) {
    activeHubClusters.forEach(c => {
      if (!volSet.has(c.cluster_name)) return;
      const ctr = getPolygonCentroid(c.cluster_geo_info);
      if (!ctr) return;
      if (hubLat && hubLng && haversineKm(hubLat, hubLng, ctr.lat, ctr.lng) > 95) return;
      pts.push(ctr);
    });
  }

  // 2. Complementa com pontos de pacotes próximos ao Hub (ignora outliers de outros estados)
  if (!pts.length) {
    results.forEach(r => {
      if (!r.lat || !r.lng) return;
      if (hubLat && hubLng && haversineKm(hubLat, hubLng, r.lat, r.lng) > 95) return;
      pts.push({ lat: r.lat, lng: r.lng });
    });
  }

  if (hubLat && hubLng) pts.push({ lat: hubLat, lng: hubLng });

  if (pts.length >= 2) {
    const lats = pts.map(p => p.lat).sort((a, b) => a - b);
    const lngs = pts.map(p => p.lng).sort((a, b) => a - b);
    const lo = Math.floor(lats.length * 0.03);
    const hi = Math.max(lo, Math.ceil(lats.length * 0.97) - 1);
    const minLat = lats[lo], maxLat = lats[hi];
    const minLng = lngs[lo], maxLng = lngs[hi];
    if (maxLat - minLat > 0.005 || maxLng - minLng > 0.005) {
      fitMapToBounds(minLat, maxLat, minLng, maxLng);
      return;
    }
  }

  if (hubLat && hubLng) {
    mapState.centerLat = hubLat;
    mapState.centerLng = hubLng;
    mapState.zoom = 11.4;
  }
  mapState.initialized = true;
  requestMapDraw();
}

function focusRegionOnMap(clusterName, fallbackLat, fallbackLng) {
  switchTab('map');
  selectedMapCluster = clusterName || '';
  if (selectedMapCluster) renderMapSideInspector(selectedMapCluster);

  const polyObj = activeHubClusters.find(c => c.cluster_name === clusterName);
  if (polyObj && polyObj.cluster_geo_info && polyObj.cluster_geo_info.coordinates) {
    let minLat = 90, maxLat = -90, minLng = 180, maxLng = -180;
    const rings = polyObj.cluster_geo_info.type === 'Polygon'
      ? [polyObj.cluster_geo_info.coordinates[0]]
      : polyObj.cluster_geo_info.coordinates.map(p => p[0]);
    rings.forEach(ring => {
      (ring || []).forEach(pt => {
        minLng = Math.min(minLng, pt[0]); maxLng = Math.max(maxLng, pt[0]);
        minLat = Math.min(minLat, pt[1]); maxLat = Math.max(maxLat, pt[1]);
      });
    });
    if (minLat < 90) {
      setTimeout(() => { resizeMapCanvas(); fitMapToBounds(minLat, maxLat, minLng, maxLng); }, 40);
      return;
    }
  }
  if (fallbackLat && fallbackLng) {
    mapState.centerLat = fallbackLat;
    mapState.centerLng = fallbackLng;
    mapState.zoom = 13;
    mapState.initialized = true;
    setTimeout(() => { resizeMapCanvas(); requestMapDraw(); }, 40);
  }
}

function getMapMetricValue(stat, metric) {
  if (!stat) return 0;
  if (metric === 'shareVol') return stat.shareVolM3;
  if (metric === 'bulky') return stat.bulky;
  if (metric === 'volRate') return stat.volRate;
  return stat.shareQty;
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

  // 1. Tiles do mapa (ArcGIS / OSM) com fallback instantâneo do tile pai enquanto o nível novo carrega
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
        // Fallback: desenha recorte do tile pai já em cache enquanto o novo nível baixa
        for (let dz = 1; dz <= 3; dz++) {
          const pz = zInt - dz;
          if (pz < 8) break;
          const div = Math.pow(2, dz);
          const ptx = Math.floor(tx / div);
          const pty = Math.floor(ty / div);
          const maxP = Math.pow(2, pz);
          const pwx = ((ptx % maxP) + maxP) % maxP;
          const pRec = tileCache.get(`${style}/${pz}/${pwx}/${pty}`);
          if (pRec && pRec.loaded) {
            const subSize = 256 / div;
            const srcX = (((tx % div) + div) % div) * subSize;
            const srcY = (((ty % div) + div) % div) * subSize;
            ctx.drawImage(pRec.img, srcX, srcY, subSize, subSize, sx, sy, tilePx + 0.6, tilePx + 0.6);
            break;
          }
        }
      }
    }
  }

  const clData = buildGeoSummary('cluster');
  const clMap = {};
  clData.list.forEach(item => { clMap[item.key] = item; });
  const metric = mapMetricEl.value;
  legendTitle.textContent = metric === 'shareVol'
    ? 'Concentração (Share Cubagem m³)'
    : (metric === 'bulky' ? 'Concentração (Qtd Pacotes Bulky)'
      : (metric === 'volRate' ? 'Taxa Interna (% Volumosos na Região)' : 'Concentração Quantitativa (Share Qtd Volumosos)'));

  let maxVal = 0.001;
  clData.list.forEach(item => {
    const v = getMapMetricValue(item, metric);
    if (v > maxVal) maxVal = v;
  });

  // 2. Raios de distância do Hub (10 / 20 / 30 km)
  if (chkRings.checked && currentHubInfo.lat && currentHubInfo.lng) {
    const hubPt = latLngToScreen(currentHubInfo.lat, currentHubInfo.lng);
    const metersPerPx = (156543.03392 * Math.cos((currentHubInfo.lat * Math.PI) / 180)) / Math.pow(2, mapState.zoom);
    [10, 20, 30].forEach(km => {
      const rPx = (km * 1000) / metersPerPx;
      if (rPx < 15) return;
      ctx.beginPath();
      ctx.arc(hubPt.x, hubPt.y, rPx, 0, Math.PI * 2);
      ctx.strokeStyle = 'rgba(37,99,235,0.45)';
      ctx.setLineDash([6, 5]);
      ctx.lineWidth = 1.4;
      ctx.stroke();
      ctx.setLineDash([]);
      ctx.font = '700 10px -apple-system, sans-serif';
      ctx.fillStyle = style === 'arcgis_sat' ? '#fff' : '#1e3a8a';
      ctx.fillText(`${km} km`, hubPt.x + 5, hubPt.y - rPx + 12);
    });
  }

  // 3. Polígonos dos Clusters SPX
  if (chkPolys.checked && activeHubClusters.length) {
    activeHubClusters.forEach(c => {
      const name = c.cluster_name || '';
      const stat = clMap[name];
      const val = getMapMetricValue(stat, metric);
      const isHover = mapState.hoverCluster === name;
      const isSel = selectedMapCluster === name;
      const geo = c.cluster_geo_info;
      if (!geo || !geo.coordinates) return;

      const rings = geo.type === 'Polygon'
        ? [geo.coordinates[0]]
        : geo.coordinates.map(p => p[0]);

      ctx.beginPath();
      rings.forEach(ring => {
        if (!ring || !ring.length) return;
        ring.forEach((pt, idx) => {
          const sp = latLngToScreen(pt[1], pt[0]);
          if (idx === 0) ctx.moveTo(sp.x, sp.y);
          else ctx.lineTo(sp.x, sp.y);
        });
        ctx.closePath();
      });

      if (stat && stat.voluminous > 0) {
        const col = heatColor(val / maxVal);
        ctx.fillStyle = col.fill;
        ctx.fill();
        ctx.strokeStyle = isSel ? '#0f172a' : (isHover ? '#1d4ed8' : col.stroke);
        ctx.lineWidth = isSel ? 3.2 : (isHover ? 2.4 : 1.4);
        ctx.stroke();
      } else if (stat && stat.total > 0) {
        ctx.fillStyle = 'rgba(148, 163, 184, 0.22)';
        ctx.fill();
        ctx.strokeStyle = isSel ? '#0f172a' : 'rgba(71, 85, 105, 0.55)';
        ctx.lineWidth = isSel ? 2.6 : 1;
        ctx.stroke();
      } else {
        ctx.strokeStyle = isHover ? 'rgba(37,99,235,0.65)' : 'rgba(100, 116, 139, 0.3)';
        ctx.lineWidth = isHover ? 1.6 : 0.9;
        ctx.stroke();
      }
    });
  }

  // 4. Pinos dos Pacotes
  if (chkPins.checked) {
    const onlyVol = chkOnlyVol.checked;
    results.forEach(r => {
      if (r.isError || !r.lat || !r.lng) return;
      const isVol = VOLUMINOUS_TYPES.has(r.sizeType);
      if (onlyVol && !isVol) return;
      const sp = latLngToScreen(r.lat, r.lng);
      if (sp.x < -12 || sp.x > w + 12 || sp.y < -12 || sp.y > h + 12) return;

      let color = '#64748b';
      let rad = 3.5;
      if (r.sizeType === 'Bulky' || r.sizeType === 'Out of Standard') { color = '#dc2626'; rad = 5.8; }
      else if (r.sizeType === 'Quasi Bulky') { color = '#f97316'; rad = 5.0; }
      else if (r.sizeType === 'Large') { color = '#eab308'; rad = 4.4; }

      ctx.beginPath();
      ctx.arc(sp.x, sp.y, rad, 0, Math.PI * 2);
      ctx.fillStyle = color;
      ctx.fill();
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth = 1.2;
      ctx.stroke();
    });
  }

  // 5. Labels Inteligentes com Anti-Colisão (prioridade: selecionado > maior volume)
  if (chkLabels.checked && activeHubClusters.length) {
    const labelCandidates = [];
    activeHubClusters.forEach(c => {
      const name = c.cluster_name || '';
      const stat = clMap[name];
      if (!stat || stat.voluminous === 0) return;
      const ctr = getPolygonCentroid(c.cluster_geo_info);
      if (!ctr) return;
      const sp = latLngToScreen(ctr.lat, ctr.lng);
      if (sp.x < 16 || sp.x > w - 16 || sp.y < 16 || sp.y > h - 16) return;
      labelCandidates.push({
        name,
        stat,
        sp,
        priority: (selectedMapCluster === name ? 1e9 : 0) + (mapState.hoverCluster === name ? 5e8 : 0) + getMapMetricValue(stat, metric) * 1000 + stat.voluminous
      });
    });

    labelCandidates.sort((a, b) => b.priority - a.priority);
    const placedBoxes = [];
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.font = '700 10.5px -apple-system, sans-serif';

    labelCandidates.forEach(item => {
      const v = getMapMetricValue(item.stat, metric);
      const valTxt = metric === 'bulky' ? `${v} B` : `${item.stat.voluminous} (${fmtNum(v, 1)}%)`;
      const txt = `${item.name} • ${valTxt}`;
      const tw = ctx.measureText(txt).width + 12;
      const th = 19;
      const box = {
        x1: item.sp.x - tw / 2 - 3,
        y1: item.sp.y - th / 2 - 3,
        x2: item.sp.x + tw / 2 + 3,
        y2: item.sp.y + th / 2 + 3
      };

      const isForced = selectedMapCluster === item.name || mapState.hoverCluster === item.name;
      if (!isForced) {
        const collides = placedBoxes.some(b => !(box.x2 < b.x1 || box.x1 > b.x2 || box.y2 < b.y1 || box.y1 > b.y2));
        if (collides) return;
      }
      placedBoxes.push(box);

      const isDark = selectedMapCluster === item.name;
      ctx.fillStyle = isDark ? 'rgba(15,23,42,0.94)' : 'rgba(255,255,255,0.92)';
      ctx.beginPath();
      ctx.roundRect(item.sp.x - tw / 2, item.sp.y - th / 2, tw, th, 5);
      ctx.fill();
      ctx.strokeStyle = isDark ? '#f97316' : 'rgba(15,23,42,0.28)';
      ctx.lineWidth = isDark ? 1.6 : 1;
      ctx.stroke();
      ctx.fillStyle = isDark ? '#fff' : '#0f172a';
      ctx.fillText(txt, item.sp.x, item.sp.y + 0.5);
    });
    ctx.textAlign = 'left';
  }

  // 6. Pino do Hub SPX
  if (currentHubInfo.lat && currentHubInfo.lng) {
    const hp = latLngToScreen(currentHubInfo.lat, currentHubInfo.lng);
    ctx.beginPath();
    ctx.arc(hp.x, hp.y, 9, 0, Math.PI * 2);
    ctx.fillStyle = '#2563eb';
    ctx.fill();
    ctx.strokeStyle = '#fff';
    ctx.lineWidth = 2.5;
    ctx.stroke();
    ctx.font = '800 11px -apple-system, sans-serif';
    ctx.fillStyle = '#fff';
    ctx.strokeStyle = '#1e3a8a';
    ctx.lineWidth = 3;
    ctx.strokeText('HUB', hp.x + 12, hp.y + 4);
    ctx.fillText('HUB', hp.x + 12, hp.y + 4);
  }

  ctx.restore();
}

function renderMapSideInspector(clusterName) {
  const clData = buildGeoSummary('cluster');
  const stat = clData.list.find(c => c.key === clusterName);
  if (!stat) {
    mapSide.innerHTML = `<h3 class="side-title">${escHtml(clusterName || 'Raio-X Quantitativo')}</h3>
      <div style="font-size:12px;color:#64748b;">Nenhum pacote do lote atual pertence a este Cluster.</div>`;
    return;
  }

  const clRows = results.filter(r => !r.isError && r.cluster === clusterName);
  const volRows = clRows.filter(r => VOLUMINOUS_TYPES.has(r.sizeType)).sort((a, b) => (b.volumeM3 || 0) - (a.volumeM3 || 0));

  const byBairro = {};
  clRows.forEach(r => {
    const b = r.bairro && r.bairro !== '-' ? r.bairro : '(Sem Bairro)';
    if (!byBairro[b]) byBairro[b] = { bairro: b, total: 0, vol: 0, bulky: 0, volM3: 0, volKg: 0 };
    byBairro[b].total++;
    if (VOLUMINOUS_TYPES.has(r.sizeType)) {
      byBairro[b].vol++;
      if (r.sizeType === 'Bulky') byBairro[b].bulky++;
      byBairro[b].volM3 += Number(r.volumeM3) || 0;
      byBairro[b].volKg += Number(r.weightKg) || 0;
    }
  });
  const bairrosSorted = Object.values(byBairro).sort((a, b) => b.vol - a.vol || b.volM3 - a.volM3);
  const routeInfo = routeSummary.find(rt => rt.cluster === clusterName);

  mapSide.innerHTML = `
    <div style="display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;">
      <h3 class="side-title">${escHtml(stat.key)}</h3>
      <button class="btn-sec btn-xs" id="btnSideFilterBr">Ver BRs na Aba 1</button>
    </div>
    <div style="font-size:11.5px;color:#475569;line-height:1.4;">
      <b>Cidade(s):</b> ${escHtml(stat.subStr)} &bull; <b>Distância Hub:</b> ${stat.avgDistKm ? fmtNum(stat.avgDistKm, 1) + ' km' : '-'}
    </div>
    <div class="side-kpis">
      <div class="side-k">
        <div class="side-kl">Volumosos (Share Qtd)</div>
        <div class="side-kv" style="color:#dc2626;">${stat.voluminous} <span style="font-size:12px;">(${fmtNum(stat.shareQty, 1)}%)</span></div>
      </div>
      <div class="side-k">
        <div class="side-kl">Share Cubagem Vol.</div>
        <div class="side-kv" style="color:#0f766e;">${fmtNum(stat.shareVolM3, 1)}%</div>
      </div>
      <div class="side-k">
        <div class="side-kl">Cubagem (Vol / Tot)</div>
        <div class="side-kv">${fmtNum(stat.voluminousM3, 2)} / ${fmtNum(stat.volumeM3, 2)} m³</div>
      </div>
      <div class="side-k">
        <div class="side-kl">Peso (Vol / Tot)</div>
        <div class="side-kv">${fmtNum(stat.voluminousKg, 0)} / ${fmtNum(stat.weightKg, 0)} kg</div>
      </div>
    </div>
    <div class="side-pills">
      <span class="pill pill-bulky">Bulky: ${stat.bulky}</span>
      <span class="pill pill-quasi">Quasi Bulky: ${stat.quasiBulky}</span>
      <span class="pill pill-large">Large: ${stat.large}</span>
      ${stat.outStd ? `<span class="pill pill-bulky">OoS: ${stat.outStd}</span>` : ''}
      <span class="pill pill-norm">XS/S/M: ${stat.smallMed}</span>
      <span class="pill pill-blue">Taxa Vol.: ${fmtNum(stat.volRate, 1)}%</span>
    </div>
    ${routeInfo ? `<div class="side-item" style="background:#eff6ff;border-color:#bfdbfe;">
      <b>Histórico Calculation Pool:</b> ${routeInfo.routes} rota(s) (${escHtml(routeInfo.vehiclesStr)})<br/>
      Custo/Pacote: <b>R$ ${fmtNum(routeInfo.costPerOrder, 2)}</b> &bull; Custo/m³: <b>R$ ${fmtNum(routeInfo.costPerM3, 2)}</b> &bull; ${fmtNum(routeInfo.kmPerStop, 2)} km/parada
    </div>` : ''}
    <div class="side-sec">Bairros neste Cluster (${bairrosSorted.length})</div>
    <div>
      ${bairrosSorted.slice(0, 10).map(b => {
        const bPct = stat.voluminous ? (b.vol / stat.voluminous) * 100 : 0;
        return `<div class="side-item" style="display:flex;justify-content:space-between;gap:8px;">
          <span><b>${escHtml(b.bairro)}</b> (${b.total} BRs)</span>
          <span style="color:#c2410c;font-weight:700;">${b.vol} vol. (${fmtNum(bPct, 0)}%) &bull; ${fmtNum(b.volM3, 2)} m³</span>
        </div>`;
      }).join('')}
    </div>
    <div class="side-sec">Maiores Volumosos (${volRows.length})</div>
    <div>
      ${volRows.length ? volRows.slice(0, 14).map(r => `
        <div class="side-item">
          <div style="display:flex;justify-content:space-between;align-items:center;">
            <b>${escHtml(r.br)}</b>
            <span class="pill ${sizePillClass(r.sizeType)}">${escHtml(r.sizeType)}</span>
          </div>
          <div style="color:#475569;margin-top:3px;">
            ${fmtNum(r.volumeM3, 4)} m³ &bull; ${fmtNum(r.weightKg, 1)} kg &bull; ${fmtNum(r.length, 0)}x${fmtNum(r.width, 0)}x${fmtNum(r.height, 0)} cm
          </div>
          <div style="color:#64748b;margin-top:1px;">${escHtml(r.bairro)} &bull; CEP ${escHtml(r.cep)}</div>
        </div>
      `).join('') : '<div style="font-size:12px;color:#64748b;margin-top:6px;">Nenhum pacote volumoso neste Cluster.</div>'}
    </div>
  `;

  const btnFilter = document.getElementById('btnSideFilterBr');
  if (btnFilter) {
    btnFilter.addEventListener('click', () => {
      filterSearch.value = clusterName;
      filterSize.value = 'VOLUMOSOS';
      renderAll();
      switchTab('brs');
    });
  }
}

// Eventos do Mapa
function findPinAt(sx, sy) {
  if (!chkPins.checked) return null;
  const onlyVol = chkOnlyVol.checked;
  let best = null, bestDist = 11;
  results.forEach(r => {
    if (r.isError || !r.lat || !r.lng) return;
    if (onlyVol && !VOLUMINOUS_TYPES.has(r.sizeType)) return;
    const sp = latLngToScreen(r.lat, r.lng);
    const d = Math.hypot(sp.x - sx, sp.y - sy);
    if (d < bestDist) { bestDist = d; best = r; }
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
    const startW = latLngToWorld(mapState.dragStartLat, mapState.dragStartLng, mapState.zoom);
    const nextLL = worldToLatLng(startW.x - dx, startW.y - dy, mapState.zoom);
    mapState.centerLat = nextLL.lat;
    mapState.centerLng = nextLL.lng;
    mapTooltip.style.display = 'none';
    requestMapDraw();
    return;
  }

  const pin = findPinAt(sx, sy);
  const ll = screenToLatLng(sx, sy);
  const clName = chkPolys.checked ? matchClusterByGeo(ll.lat, ll.lng, activeHubClusters) : '';

  if (clName !== mapState.hoverCluster) {
    mapState.hoverCluster = clName;
    requestMapDraw();
  }

  if (pin) {
    mapTooltip.innerHTML = `
      <b>${escHtml(pin.br)}</b> (${escHtml(pin.sizeType)})<br/>
      Cluster: <b>${escHtml(pin.cluster)}</b><br/>
      ${escHtml(pin.bairro)} &bull; ${escHtml(pin.cidade)}<br/>
      Volume: <b>${fmtNum(pin.volumeM3, 4)} m³</b> &bull; Peso: <b>${fmtNum(pin.weightKg, 2)} kg</b>
    `;
    mapTooltip.style.left = `${Math.min(rect.width - 260, sx + 14)}px`;
    mapTooltip.style.top = `${Math.max(10, sy - 14)}px`;
    mapTooltip.style.display = 'block';
  } else if (clName) {
    const stat = buildGeoSummary('cluster').list.find(x => x.key === clName);
    if (stat) {
      mapTooltip.innerHTML = `
        <b>${escHtml(stat.key)}</b> (${escHtml(stat.subStr)})<br/>
        Volumosos: <b>${stat.voluminous} / ${stat.total}</b> (${fmtNum(stat.volRate, 1)}%)<br/>
        Bulky: <b>${stat.bulky}</b> &bull; QB: <b>${stat.quasiBulky}</b> &bull; Large: <b>${stat.large}</b><br/>
        Share Qtd: <b>${fmtNum(stat.shareQty, 1)}%</b> &bull; Share m³: <b>${fmtNum(stat.shareVolM3, 1)}%</b><br/>
        Cubagem Vol.: <b>${fmtNum(stat.voluminousM3, 3)} m³</b> &bull; Peso Vol.: <b>${fmtNum(stat.voluminousKg, 0)} kg</b>
      `;
    } else {
      mapTooltip.innerHTML = `<b>${escHtml(clName)}</b><br/>Sem pacotes no lote atual.`;
    }
    mapTooltip.style.left = `${Math.min(rect.width - 260, sx + 14)}px`;
    mapTooltip.style.top = `${Math.max(10, sy - 14)}px`;
    mapTooltip.style.display = 'block';
  } else {
    mapTooltip.style.display = 'none';
  }
});

mapCanvas.addEventListener('mouseleave', () => {
  mapTooltip.style.display = 'none';
  mapState.hoverCluster = '';
  requestMapDraw();
});

mapCanvas.addEventListener('click', e => {
  if (mapState.dragMoved) return;
  const rect = mapCanvas.getBoundingClientRect();
  const sx = e.clientX - rect.left;
  const sy = e.clientY - rect.top;
  const pin = findPinAt(sx, sy);
  if (pin && pin.cluster && pin.cluster !== '-') {
    selectedMapCluster = pin.cluster;
    renderMapSideInspector(selectedMapCluster);
    requestMapDraw();
    return;
  }
  const ll = screenToLatLng(sx, sy);
  const clName = matchClusterByGeo(ll.lat, ll.lng, activeHubClusters);
  if (clName) {
    selectedMapCluster = clName;
    renderMapSideInspector(clName);
    requestMapDraw();
  }
});

mapCanvas.addEventListener('wheel', e => {
  e.preventDefault();
  const rect = mapCanvas.getBoundingClientRect();
  const sx = e.clientX - rect.left;
  const sy = e.clientY - rect.top;
  const before = screenToLatLng(sx, sy);
  let rawDy = e.deltaY;
  if (e.deltaMode === 1) rawDy *= 24;
  else if (e.deltaMode === 2) rawDy *= 240;
  const sensitivity = e.ctrlKey ? 0.008 : 0.0022;
  const delta = Math.max(-0.22, Math.min(0.22, -rawDy * sensitivity));
  if (Math.abs(delta) < 0.001) return;
  mapState.zoom = Math.max(8, Math.min(18, mapState.zoom + delta));
  const after = screenToLatLng(sx, sy);
  mapState.centerLat += before.lat - after.lat;
  mapState.centerLng += before.lng - after.lng;
  requestMapDraw();
}, { passive: false });

btnZoomIn.addEventListener('click', () => { mapState.zoom = Math.min(18, Math.floor(mapState.zoom) + 1); requestMapDraw(); });
btnZoomOut.addEventListener('click', () => { mapState.zoom = Math.max(8, Math.ceil(mapState.zoom) - 1); requestMapDraw(); });
btnMapFit.addEventListener('click', fitMapToBatch);
btnMapHub.addEventListener('click', () => {
  if (currentHubInfo.lat && currentHubInfo.lng) {
    mapState.centerLat = currentHubInfo.lat;
    mapState.centerLng = currentHubInfo.lng;
    mapState.zoom = 11.6;
    requestMapDraw();
  }
});
btnMapPng.addEventListener('click', () => {
  drawMap();
  try {
    const a = document.createElement('a');
    a.href = mapCanvas.toDataURL('image/png');
    a.download = `spx_mapa_volumosos_${new Date().toISOString().slice(0, 10)}.png`;
    a.click();
  } catch (e) {
    statusLine.textContent = `Não foi possível exportar PNG: ${e.message}`;
  }
});

[mapMetricEl, mapStyleEl, chkPolys, chkPins, chkOnlyVol, chkLabels, chkRings].forEach(el => {
  el.addEventListener('change', () => {
    requestMapDraw();
    if (el === mapStyleEl) scheduleSave();
  });
});
window.addEventListener('resize', () => {
  if (document.getElementById('pane-map').classList.contains('active')) requestMapDraw();
});

// --- Ações Principais ---
btnRun.addEventListener('click', async () => {
  const brs = parseBrs(brInput.value);
  if (!brs.length) {
    statusLine.textContent = 'Nenhum código BR válido encontrado.';
    return;
  }

  stopped = false;
  sensitiveBlockedCount = 0;
  results = [];
  renderAll();
  btnRun.disabled = true;
  btnStop.style.display = 'inline-flex';
  progWrap.style.display = 'block';
  progBar.style.width = '0%';
  statusLine.textContent = 'Carregando configurações, CEP destinatário (AWB), Collection Pool e medições (cubagem/peso)...';

  const csrf = await getCsrfToken();
  const [, poolMap, buyerCepMap, measMap] = await Promise.all([
    ensureConfigMaps(csrf),
    fetchCollectionPoolMap(brs, csrf),
    fetchBuyerCepMap(brs, csrf),
    fetchMeasurementMap(brs, csrf),
    initHubContext()
  ]);

  let done = 0;
  const concurrency = 4;
  let idx = 0;

  async function worker() {
    while (idx < brs.length && !stopped) {
      const current = brs[idx++];
      let row;
      try {
        row = await fetchBr(current, csrf, poolMap[current], measMap[current], buyerCepMap[current]);
      } catch (e) {
        row = {
          br: current, status: `Erro: ${e.message}`, cep: '-', sizeType: '-', cluster: '-',
          bairro: '-', cidade: '-', destHub: '-', destStationId: 0, lat: 0, lng: 0,
          length: 0, width: 0, height: 0, volumeM3: 0, weightKg: 0, measSource: '-', isError: true
        };
      }
      results.push(row);
      done++;
      const pct = Math.round((done / brs.length) * 100);
      progBar.style.width = `${pct}%`;
      statusLine.textContent = `Processando: ${done} / ${brs.length} (${pct}%)`;
      if (done % 5 === 0 || done === brs.length) {
        renderAll();
        scheduleSave();
      }
    }
  }

  await Promise.all(Array.from({ length: Math.min(concurrency, brs.length) }, worker));

  const firstSt = results.find(r => r.destStationId)?.destStationId;
  if (firstSt && firstSt !== currentHubInfo.stationId) {
    await initHubContext(firstSt);
  }

  mapState.initialized = false;
  renderAll();
  scheduleSave();
  btnRun.disabled = false;
  btnStop.style.display = 'none';
  statusLine.textContent = stopped
    ? `Interrompido em ${done} / ${brs.length} (salvo na memória).`
    : `Concluído: ${done} BR(s) consultado(s) e salvo(s) na memória.`;
});

btnStop.addEventListener('click', () => { stopped = true; });

btnOpenMapTop.addEventListener('click', () => {
  const cl = btnOpenMapTop.dataset.cluster;
  if (cl) focusRegionOnMap(cl, 0, 0);
});

btnCopyExec.addEventListener('click', async () => {
  const txt = buildExecutiveSummaryText();
  if (!txt) return;
  await navigator.clipboard.writeText(txt);
  statusLine.textContent = 'Resumo Quantitativo copiado! Pronto para colar no WhatsApp ou E-mail.';
});

if (btnLoadRoutes) btnLoadRoutes.addEventListener('click', async () => {
  const count = Math.max(5, Math.min(100, Number(ctCountEl.value) || 24));
  btnLoadRoutes.disabled = true;
  routeStatus.textContent = `Consultando últimas ${count} tarefas de cálculo...`;
  try {
    const csrf = await getCsrfToken();
    const listData = await apiGet(`/api/spx/lmroute/adminapi/calculation_task/list?count=${count}`, csrf);
    const tasks = (listData.list || []).filter(t => t.calculation_task_id);
    const agg = {};
    let loaded = 0;

    for (const t of tasks) {
      try {
        const resData = await apiGet(`/api/spx/lmroute/adminapi/calculation_task/result/list?calculation_task_id=${encodeURIComponent(t.calculation_task_id)}`, csrf);
        (resData.list || []).forEach(rt => {
          const cl = rt.cluster_name || t.majority_cluster_name || '(Sem Cluster)';
          if (!agg[cl]) {
            agg[cl] = { cluster: cl, routes: 0, vehicles: {}, orders: 0, stops: 0, distM: 0, volCm3: 0, cost: 0 };
          }
          const a = agg[cl];
          a.routes++;
          const vName = rt.vehicle_name || 'N/A';
          a.vehicles[vName] = (a.vehicles[vName] || 0) + 1;
          a.orders += Number(rt.order_number) || 0;
          a.stops += Number(rt.stop_number) || 0;
          a.distM += Number(rt.route_distance) || 0;
          a.volCm3 += Number(rt.route_volume) || 0;
          a.cost += Number(rt.cost) || 0;
        });
      } catch (_) {}
      loaded++;
      routeStatus.textContent = `Lendo rotas: ${loaded} / ${tasks.length} tarefas...`;
    }

    routeSummary = Object.values(agg).map(a => {
      const distKm = a.distM / 1000;
      const volM3 = a.volCm3 / 1000000;
      const vehiclesStr = Object.entries(a.vehicles)
        .sort((x, y) => y[1] - x[1])
        .map(([k, v]) => `${v}x ${k}`)
        .join(', ');
      return {
        cluster: a.cluster, routes: a.routes, vehiclesStr, orders: a.orders, stops: a.stops,
        distKm, kmPerStop: a.stops ? distKm / a.stops : 0, volM3, cost: a.cost,
        costPerOrder: a.orders ? a.cost / a.orders : 0,
        costPerM3: volM3 > 0 ? a.cost / volM3 : 0
      };
    }).sort((a, b) => b.costPerOrder - a.costPerOrder);

    renderRoutes();
    if (selectedMapCluster) renderMapSideInspector(selectedMapCluster);
    scheduleSave();
    routeStatus.textContent = `Pronto: ${tasks.length} tarefa(s) analisada(s), ${routeSummary.length} cluster(s).`;
  } catch (e) {
    routeStatus.textContent = `Erro ao carregar rotas: ${e.message}`;
  } finally {
    btnLoadRoutes.disabled = false;
  }
});

fileInput.addEventListener('change', e => {
  const file = e.target.files[0];
  if (!file) return;
  const reader = new FileReader();
  reader.onload = () => { brInput.value = reader.result || ''; scheduleSave(); };
  reader.readAsText(file);
});

brInput.addEventListener('input', scheduleSave);
filterSearch.addEventListener('input', renderAll);
filterSize.addEventListener('change', renderAll);
radarSearch.addEventListener('input', renderAll);
clusterSortEl.addEventListener('change', renderAll);

function downloadCsv(filename, header, rows) {
  const lines = [header.join(';')];
  rows.forEach(vals => {
    lines.push(vals.map(v => `"${String(v).replace(/"/g, '""')}"`).join(';'));
  });
  const blob = new Blob(['\uFEFF' + lines.join('\n')], { type: 'text/csv;charset=utf-8;' });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  a.click();
  URL.revokeObjectURL(url);
}

async function copyTsv(header, rows, msg) {
  const lines = [header.join('\t'), ...rows.map(r => r.join('\t'))];
  await navigator.clipboard.writeText(lines.join('\n'));
  statusLine.textContent = msg;
}

btnCsv.addEventListener('click', () => {
  const header = ['BR', 'Status', 'CEP', 'Size Type', 'Cluster', 'Bairro', 'Cidade', 'Destination Hub', 'Peso (kg)', 'Volume (m3)', 'Comp (cm)', 'Larg (cm)', 'Alt (cm)', 'Origem Medicao'];
  const rows = results.map(r => [
    r.br, r.status, r.cep, r.sizeType, r.cluster, r.bairro, r.cidade, r.destHub,
    fmtCsvNum(r.weightKg, 2), fmtCsvNum(r.volumeM3, 4), fmtCsvNum(r.length, 1), fmtCsvNum(r.width, 1), fmtCsvNum(r.height, 1), r.measSource || '-'
  ]);
  downloadCsv(`spx_batch_brs_${new Date().toISOString().slice(0, 10)}.csv`, header, rows);
});

btnCopy.addEventListener('click', () => {
  const header = ['BR', 'Status', 'CEP', 'Size Type', 'Cluster', 'Bairro', 'Cidade', 'Destination Hub', 'Peso (kg)', 'Volume (m3)', 'Comp (cm)', 'Larg (cm)', 'Alt (cm)', 'Origem Medicao'];
  const rows = results.map(r => [
    r.br, r.status, r.cep, r.sizeType, r.cluster, r.bairro, r.cidade, r.destHub,
    fmtCsvNum(r.weightKg, 2), fmtCsvNum(r.volumeM3, 4), fmtCsvNum(r.length, 1), fmtCsvNum(r.width, 1), fmtCsvNum(r.height, 1), r.measSource || '-'
  ]);
  copyTsv(header, rows, 'Tabela de BRs copiada para a área de transferência!');
});

function getGeoExportData() {
  const geo = buildGeoSummary(activeGeoLevel);
  const lbl = activeGeoLevel === 'bairro' ? 'Bairro (Cidade)' : (activeGeoLevel === 'cidade' ? 'Cidade' : 'Cluster');
  const sub = activeGeoLevel === 'cluster' ? 'Cidades' : 'Clusters';
  const header = [lbl, sub, 'Total BRs', 'Volumosos', 'Bulky', 'Quasi Bulky', 'Large', 'Out of Standard', 'XS/S/M', 'Share Qtd Vol (%)', 'Share Cubagem Vol (%)', 'Taxa Vol Regiao (%)', 'Vol Volumosos (m3)', 'Peso Volumosos (kg)', 'Dist Hub (km)'];
  const rows = geo.list.map(c => [
    c.key, c.subStr, c.total, c.voluminous, c.bulky, c.quasiBulky, c.large, c.outStd, c.smallMed,
    fmtCsvNum(c.shareQty, 1), fmtCsvNum(c.shareVolM3, 1), fmtCsvNum(c.volRate, 1),
    fmtCsvNum(c.voluminousM3, 4), fmtCsvNum(c.voluminousKg, 2), c.avgDistKm ? fmtCsvNum(c.avgDistKm, 1) : ''
  ]);
  return { header, rows };
}

btnClusterCsv.addEventListener('click', () => {
  const { header, rows } = getGeoExportData();
  downloadCsv(`spx_quantitativo_volumosos_${activeGeoLevel}_${new Date().toISOString().slice(0, 10)}.csv`, header, rows);
});

btnClusterCopy.addEventListener('click', () => {
  const { header, rows } = getGeoExportData();
  copyTsv(header, rows, `Ranking quantitativo por ${activeGeoLevel} copiado!`);
});

if (btnRouteCsv) btnRouteCsv.addEventListener('click', () => {
  const header = ['Cluster', 'Rotas', 'Veiculos', 'Pacotes', 'Paradas', 'Distancia (km)', 'km/Parada', 'Volume Rotas (m3)', 'Custo Total (R$)', 'Custo/Pacote (R$)', 'Custo/m3 (R$)'];
  const rows = routeSummary.map(r => [
    r.cluster, r.routes, r.vehiclesStr, r.orders, r.stops,
    fmtCsvNum(r.distKm, 2), fmtCsvNum(r.kmPerStop, 2), fmtCsvNum(r.volM3, 4), fmtCsvNum(r.cost, 2), fmtCsvNum(r.costPerOrder, 2), r.volM3 > 0 ? fmtCsvNum(r.costPerM3, 2) : ''
  ]);
  downloadCsv(`spx_custos_rotas_${new Date().toISOString().slice(0, 10)}.csv`, header, rows);
});

if (btnRouteCopy) btnRouteCopy.addEventListener('click', () => {
  const header = ['Cluster', 'Rotas', 'Veiculos', 'Pacotes', 'Paradas', 'Distancia (km)', 'km/Parada', 'Volume Rotas (m3)', 'Custo Total (R$)', 'Custo/Pacote (R$)', 'Custo/m3 (R$)'];
  const rows = routeSummary.map(r => [
    r.cluster, r.routes, r.vehiclesStr, r.orders, r.stops,
    fmtCsvNum(r.distKm, 2), fmtCsvNum(r.kmPerStop, 2), fmtCsvNum(r.volM3, 4), fmtCsvNum(r.cost, 2), fmtCsvNum(r.costPerOrder, 2), r.volM3 > 0 ? fmtCsvNum(r.costPerM3, 2) : ''
  ]);
  copyTsv(header, rows, 'Tabela de custos por Cluster copiada!');
});

btnClear.addEventListener('click', () => {
  brInput.value = '';
  results = [];
  routeSummary = [];
  selectedMapCluster = '';
  progWrap.style.display = 'none';
  if (routeStatus) routeStatus.textContent = '';
  statusLine.textContent = 'Dados limpos. Cole os BRs acima e clique em Consultar Lote.';
  chrome.storage.local.remove([STORAGE_KEY], () => {
    savedTag.textContent = 'Memória limpa';
  });
  renderAll();
  renderRoutes();
  requestMapDraw();
});

loadSavedState();
