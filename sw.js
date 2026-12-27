/* Muhaffiz Quran Exam — Network-First Offline Service Worker (v7)
 * Keeps app shell + Quran Lab TajweedFormer loader cached for offline recitation
 * while always preferring fresh network copies when online. */
const CACHE_NAME = 'muhaffiz-v7.2-cache';
const CORE_ASSETS = [
  './',
  './index.html',
  './tajweed-engine.js',
  './tajweed-engine.js?v=7.2',
  './manifest.json'
];
const LOADER_URLS = [
  'https://web.quranlab.ai/4/loader.js',
  'https://web2.quranlab.ai/4/loader.js'
];

self.addEventListener('install', event => {
  event.waitUntil(
    caches.open(CACHE_NAME).then(async cache => {
      await cache.addAll(CORE_ASSETS).catch(() => {});
      for (const u of LOADER_URLS) {
        try {
          const resp = await fetch(u, { mode: 'cors' });
          if (resp && resp.ok) await cache.put(u, resp);
        } catch {}
      }
    }).then(() => self.skipWaiting())
  );
});

self.addEventListener('activate', event => {
  event.waitUntil(
    caches.keys().then(keys =>
      Promise.all(keys.filter(k => k !== CACHE_NAME).map(k => caches.delete(k)))
    ).then(() => self.clients.claim())
  );
});

self.addEventListener('fetch', event => {
  const req = event.request;
  if (req.method !== 'GET') return;

  const url = new URL(req.url);
  const isSameOrigin = url.origin === self.location.origin;
  const isLoader = LOADER_URLS.includes(req.url);
  if (!isSameOrigin && !isLoader) return;

  // Network-first so updates land immediately; fall back to cache offline
  event.respondWith(
    fetch(req).then(resp => {
      if (resp && resp.ok) {
        const clone = resp.clone();
        caches.open(CACHE_NAME).then(c => c.put(req, clone)).catch(() => {});
      }
      return resp;
    }).catch(() => caches.match(req).then(hit => hit || caches.match('./index.html')))
  );
});
