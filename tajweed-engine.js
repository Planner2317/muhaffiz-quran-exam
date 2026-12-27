/* ============================================================================
 * Muhaffiz TajweedFormer V4 Engine & Continuous Phoneme Aligner (v7)
 * Built on Quran Lab's TajweedFormer V4 Web SDK (API 4, NPL-1.3 waqf license)
 *
 * Responsibilities:
 *  1. Manage QuranLab.TajweedClient / TajweedModel lifecycle, key storage,
 *     prefetch progress, reference pack download, and clean error reporting.
 *  2. Provide Arabic <-> TJ3 38-token phoneme utilities:
 *       - Render heard TJ3 phoneme tokens as readable Arabic text with harakat.
 *       - Convert Uthmani Arabic (with harakat) to TJ3 phoneme sequences as a
 *         resilient fallback when reference pack data is not yet loaded.
 *       - Align model.reference.words(surah, ayah) to Mushaf display words
 *         (handling Muqatta'ah grouping via stoppableAfter===false and vocative
 *         splits such as يَٰٓأَيُّهَا <-> يا + أيها).
 *  3. Continuous phoneme-stream prefix & sliding-window aligner for Hidden Mushaf
 *     (supports wasl, waqf, ibtida, cross-ayah forms, Isti'adha/Basmala skip,
 *     repetition guard, strict & flow modes, and non-blocking Tajweed tips).
 *  4. Full-ayah phonetic evaluator for Exam recitation (recite_next/recite_range)
 *     plus PCM -> WAV encoder for conflict-free audio replay.
 * ============================================================================ */
(function (root) {
  'use strict';

  const STORAGE_QL_KEY = 'muhaffiz_quranlab_key_v1';
  const STORAGE_ENGINE_PREF = 'muhaffiz_speech_engine_v1'; // 'auto' | 'tajweedformer' | 'webspeech'

  // Optional default public web key (web keys are origin-locked by Quran Lab).
  // Users can also paste their key once in the in-app settings modal or pass ?qlkey=qlk_v1_...
  const DEFAULT_QURANLAB_KEY = '';

  // Exact TajweedFormer V4 vocabulary (tokens.txt, ids 0..37)
  const TJ3_TOKENS = Object.freeze([
    '<blk>', '|',
    'ء', 'ب', 'ت', 'ث', 'ج', 'ح', 'خ', 'د', 'ذ', 'ر', 'ز', 'س', 'ش',
    'ص', 'ض', 'ط', 'ظ', 'ع', 'غ', 'ف', 'ق', 'ك', 'ل', 'م', 'ن', 'ه', 'و', 'ي',
    'ں',
    'a', 'i', 'u', 'aa', 'ii', 'uu',
    '<foreign>'
  ]);

  const TJ3_ID = Object.freeze(
    TJ3_TOKENS.reduce((acc, tok, idx) => { acc[tok] = idx; return acc; }, {})
  );

  const BLANK_ID = 0;
  const WORD_BAR_ID = 1;
  const NASAL_ID = 30;
  const FOREIGN_ID = 37;

  const isVowelId = id => id >= 31 && id <= 36;
  const isShortVowelId = id => id >= 31 && id <= 33;
  const isLongVowelId = id => id >= 34 && id <= 36;
  const isConsonantId = id => id >= 2 && id <= 29;

  // Confusable Arabic consonant pairs (gentle penalty in tolerant mode)
  const CONFUSABLE_PAIRS = new Set([
    '10:12', '12:10', // ذ ↔ ز
    '5:13', '13:5',   // ث ↔ س
    '16:18', '18:16', // ض ↔ ظ
    '10:18', '18:10', // ذ ↔ ظ
    '16:9', '9:16',   // ض ↔ د
    '17:4', '4:17',   // ط ↔ ت
    '15:13', '13:15', // ص ↔ س
    '22:23', '23:22', // ق ↔ ك
    '7:27', '27:7',   // ح ↔ ه
    '2:19', '19:2',   // ء ↔ ع
    '26:30', '30:26', // ن ↔ ں (ikhfa nasal)
    '25:30', '30:25', // م ↔ ں
    '26:25', '25:26'  // ن ↔ م (idgham/iqlab boundary)
  ]);

  // Precomputed TJ3 sequences for Isti'adha and Basmala (for intro skipping)
  const INTRO_PHONEME_SEQS = [
    // أَعُوذُ بِاللَّهِ مِنَ الشَّيْطَانِ الرَّجِيمِ
    [2, 31, 19, 36, 10, 33, 3, 32, 24, 34, 27, 32, 25, 32, 26, 31, 14, 31, 29, 17, 34, 26, 32, 11, 31, 6, 35, 25],
    // أَعُوذُ بِاللَّهِ السَّمِيعِ الْعَلِيمِ مِنَ الشَّيْطَانِ الرَّجِيمِ
    [2, 31, 19, 36, 10, 33, 3, 32, 24, 34, 27, 32, 13, 31, 25, 35, 19, 32, 24, 19, 31, 24, 35, 25, 32, 25, 32, 26, 31, 14, 31, 29, 17, 34, 26, 32, 11, 31, 6, 35, 25],
    // بِسْمِ اللَّهِ الرَّحْمَٰنِ الرَّحِيمِ (both waqf and wasl endings)
    [3, 32, 13, 25, 32, 24, 34, 27, 32, 11, 31, 7, 25, 34, 26, 32, 11, 31, 7, 35, 25],
    [3, 32, 13, 25, 32, 24, 34, 27, 32, 11, 31, 7, 25, 34, 26, 32, 11, 31, 7, 35, 25, 32]
  ];

  // ==========================================================================
  // 1. PHONEME <-> READABLE ARABIC CONVERSION
  // ==========================================================================

  /**
   * Convert a TJ3 token id array into human-readable vocalized Arabic text
   * so the learner always sees familiar Arabic (never raw ASCII ids/phonemes).
   */
  function tj3ToReadableArabic(ids) {
    if (!ids || !ids.length) return '';
    let out = '';
    for (let i = 0; i < ids.length; i++) {
      const id = ids[i];
      if (id === BLANK_ID || id === FOREIGN_ID) continue;
      if (id === WORD_BAR_ID) {
        if (out && !out.endsWith(' ')) out += ' ';
        continue;
      }
      if (id === NASAL_ID) {
        out += 'نْ';
        continue;
      }
      if (id === 31) { if (!/[َُِ]$/.test(out)) out += 'َ'; continue; }         // a
      if (id === 32) { if (!/[َُِ]$/.test(out)) out += 'ِ'; continue; }         // i
      if (id === 33) { if (!/[َُِ]$/.test(out)) out += 'ُ'; continue; }         // u
      if (id === 34) { out = out.replace(/[َُِ]$/, '') + 'َا'; continue; }      // aa
      if (id === 35) { out = out.replace(/[َُِ]$/, '') + 'ِي'; continue; }      // ii
      if (id === 36) { out = out.replace(/[َُِ]$/, '') + 'ُو'; continue; }      // uu
      if (id === 2) {
        // Render initial hamza naturally according to its following vowel
        const next = ids[i + 1];
        const prev = ids[i - 1];
        const atWordStart = i === 0 || prev === WORD_BAR_ID;
        if (atWordStart) {
          if (next === 32 || next === 35) out += 'إ';
          else if (next === 34) { out += 'آ'; i++; continue; }
          else out += 'أ';
        } else {
          out += 'ء';
        }
        continue;
      }
      const ch = TJ3_TOKENS[id];
      if (ch) out += ch;
    }
    return out.replace(/\s+/g, ' ').trim();
  }

  /**
   * Lightweight Uthmani/Vocalized Arabic word -> TJ3 phoneme IDs fallback.
   * Used ONLY if Quran Lab's official reference pack isn't downloaded yet or
   * when splitting/aligning merged Uthmani tokens (e.g. يَٰٓأَيُّهَا).
   */
  const CHAR_TO_TJ3 = {
    'ء': 2, 'أ': 2, 'إ': 2, 'ؤ': 2, 'ئ': 2,
    'ب': 3, 'ت': 4, 'ة': 4, 'ث': 5, 'ج': 6, 'ح': 7, 'خ': 8,
    'د': 9, 'ذ': 10, 'ر': 11, 'ز': 12, 'س': 13, 'ش': 14,
    'ص': 15, 'ض': 16, 'ط': 17, 'ظ': 18, 'ع': 19, 'غ': 20,
    'ف': 21, 'ق': 22, 'ك': 23, 'ک': 23, 'ل': 24, 'م': 25,
    'ن': 26, 'ه': 27, 'و': 28, 'ي': 29, 'ى': 29, 'ی': 29
  };

  const SUN_LETTERS = new Set(['ت', 'ث', 'د', 'ذ', 'ر', 'ز', 'س', 'ش', 'ص', 'ض', 'ط', 'ظ', 'ل', 'ن']);

  function arabicWordToTj3Fallback(word) {
    if (!word) return [];
    const bare = word
      .replace(/[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED\u0640\u08D3-\u08FF]/g, '')
      .replace(/[ٱأإآ]/g, 'ا')
      .trim();
    if (bare === 'الم') return [2, 31, 24, 32, 21, 24, 34, 25, 35, 25];
    if (bare === 'ن') return [26, 36, 26];
    if (bare === 'الله' || bare === 'لله') {
      return bare === 'لله' ? [24, 32, 24, 34, 27, 32] : [24, 34, 27, 33];
    }

    const out = [];
    const chars = Array.from(word);
    for (let i = 0; i < chars.length; i++) {
      const c = chars[i];
      const nxt = chars[i + 1] || '';
      const nxt2 = chars[i + 2] || '';

      // Skip Quranic annotation signs, tatweel, sukun, shadda, small high signs
      if (/[\u0610-\u061A\u06D6-\u06ED\u0640\u0651\u0652\u0653\u0654\u0655\u06DF-\u06E8\u08D3-\u08FF]/.test(c)) {
        continue;
      }

      // Silent alif with small high rounded zero (e.g. ءَامَنُوٓا۟)
      if ((c === 'ا' || c === 'ٱ') && nxt === '\u06DF') {
        i++;
        continue;
      }

      // Hamzat al-wasl (ٱ): silent inside a word (e.g. بِٱلْغَيْبِ), optional in wasl at start
      if (c === 'ٱ') {
        continue;
      }

      // Solar lam (اللام الشمسية): silent ل preceded by ٱ/ا and followed by a sun letter with shadda
      if (c === 'ل' && i > 0 && (chars[i - 1] === 'ٱ' || chars[i - 1] === 'ا') && SUN_LETTERS.has(nxt) && nxt2 === '\u0651') {
        continue;
      }

      if (c === 'آ') {
        out.push(2, 34);
        continue;
      }

      // Silent waw/yaa carrier before dagger alif (ٱلصَّلَوٰةَ, ٱلزَّكَوٰةَ, ٱلْحَيَوٰةَ, عَلَىٰ)
      if ((c === 'و' || c === 'ى' || c === 'ي') && nxt === '\u0670') {
        if (out.length && out[out.length - 1] === 31) out[out.length - 1] = 34;
        else out.push(34);
        i++;
        continue;
      }

      if (c === 'ا') {
        if (out.length && out[out.length - 1] === 31) out[out.length - 1] = 34;
        else if (i === 0) out.push(2, 31);
        else out.push(34);
        continue;
      }
      if (c === '\u0670') { // dagger alif
        if (out.length && out[out.length - 1] === 31) out[out.length - 1] = 34;
        else out.push(34);
        continue;
      }
      if (c === '\u064E') { out.push(31); continue; }        // fatha
      if (c === '\u0650') { out.push(32); continue; }        // kasra
      if (c === '\u064F') { out.push(33); continue; }        // damma
      if (c === '\u064B') { out.push(31, 26); continue; }    // fathatan
      if (c === '\u064D') { out.push(32, 26); continue; }    // kasratan
      if (c === '\u064C') { out.push(33, 26); continue; }    // dammatan

      // Alif maqsurah (ى) after fathatan (هُدًۭى) -> replace tanwin with alif/fatha cleanly
      if (c === 'ى' && out.length >= 2 && out[out.length - 1] === 26 && out[out.length - 2] === 31) {
        continue;
      }
      if (c === 'و' && out.length && out[out.length - 1] === 33) {
        if (!nxt || !/[\u064B-\u0650\u0651]/.test(nxt)) {
          out[out.length - 1] = 36;
          continue;
        }
      }
      if ((c === 'ي' || c === 'ى') && out.length && out[out.length - 1] === 32) {
        if (!nxt || !/[\u064B-\u0650\u0651]/.test(nxt)) {
          out[out.length - 1] = 35;
          continue;
        }
      }
      if (c === 'ى' && out.length && out[out.length - 1] === 31) {
        out[out.length - 1] = 34;
        continue;
      }

      const id = CHAR_TO_TJ3[c];
      if (id !== undefined) out.push(id);
    }
    return out;
  }

  /**
   * Expand a word's base legal forms with natural waqf (sukun/taa-marbuta->haa),
   * ibtida (leading أَ before ال), tanwin/idgham-drop, and soft medial hamza variants
   * so normal recitation pauses and phone-mic nuances never get falsely rejected.
   */
  function expandLegalWordForms(baseForms, wordDisplay) {
    const out = [];
    const seen = new Set();
    const add = arr => {
      if (!arr || !arr.length || out.length >= 16) return;
      const k = arr.join(',');
      if (!seen.has(k)) { seen.add(k); out.push(arr); }
    };

    const seeds = Array.isArray(baseForms) ? baseForms.filter(f => f && f.length) : [];
    for (let i = 0; i < seeds.length; i++) add(seeds[i]);

    const snapshot = out.slice();
    const endsTaaMarbuta = typeof wordDisplay === 'string' && /ة[\u064B-\u065F\u0670\u06D6-\u06ED]*$/.test(wordDisplay);

    for (let i = 0; i < snapshot.length; i++) {
      const f = snapshot[i];
      // 1) Waqf sukun form: drop trailing short vowel (a/i/u)
      if (f.length >= 3 && isShortVowelId(f[f.length - 1])) {
        const noV = f.slice(0, -1);
        add(noV);
        if (endsTaaMarbuta && noV[noV.length - 1] === 4) {
          add(noV.slice(0, -1).concat(27)); // ة -> هـ at waqf
        }
      }
      // 2) Trailing tanwin noon drop (waqf / idgham: أَحَدٌ -> أَحَد, هُدًى -> هُدَى)
      if (f.length >= 4 && f[f.length - 1] === 26 && isShortVowelId(f[f.length - 2])) {
        add(f.slice(0, -1));
        if (f[f.length - 2] === 31) add(f.slice(0, -2).concat(34)); // fathatan waqf -> aa
        add(f.slice(0, -2)); // sukun waqf
      }
      // 3) Wasl <-> Ibtida for ال words
      if (f.length >= 3 && f[0] === 24) {
        add([2, 31].concat(f));
      } else if (f.length >= 5 && f[0] === 2 && isShortVowelId(f[1]) && f[2] === 24) {
        add(f.slice(2));
      }
      // 4) Idgham noon/meem particles (e.g. مِنْ stored as [25, 32] in idgham -> also allow [25, 32, 26] & [25, 32, 30])
      if (f.length === 2 && (f[0] === 25 || f[0] === 19 || f[0] === 2) && isShortVowelId(f[1])) {
        add(f.concat(26));
        add(f.concat(30));
      }
      // 5) Softened medial hamza (e.g. يُؤْمِنُونَ -> يُومِنُونَ, مُؤْمِن -> مُومِن)
      for (let k = 1; k < f.length - 1; k++) {
        if (f[k] === 2 && f[k - 1] === 33) {
          add(f.slice(0, k - 1).concat([36], f.slice(k + 1)));
          break;
        }
      }
    }
    return out;
  }

  /** Fold Egyptian/everyday confusable consonants for tolerant consonant-skeleton confirmation. */
  function foldConsonantId(id) {
    if (id === 10 || id === 18) return 12; // ذ / ظ -> ز
    if (id === 5) return 13;               // ث -> س
    if (id === 16) return 9;               // ض -> د
    if (id === 30) return 26;              // ں -> ن
    return id;
  }

  /** Extract consonant skeleton (ids 2..29) for structural word matching. */
  function consonantSkeleton(ids, fold) {
    const out = [];
    for (let i = 0; i < ids.length; i++) {
      const id = ids[i];
      if (isConsonantId(id)) out.push(fold ? foldConsonantId(id) : id);
      else if (id === NASAL_ID) out.push(26);
    }
    return out;
  }

  // ==========================================================================
  // 2. WEIGHTED PHONEME DISTANCE & CONTINUOUS STREAM ALIGNMENT
  // ==========================================================================

  /**
   * Quran-aware substitution cost between heard token a and expected token b.
   * Tolerant mode focuses strongly on word identity (consonants) so phone-mic
   * vowel noise never stalls memorization flow.
   */
  function phonemeSubCost(heardId, expId, tolerant) {
    if (heardId === expId) return 0;
    // Vowel length swap (a <-> aa, i <-> ii, u <-> uu)
    if (isVowelId(heardId) && isVowelId(expId)) {
      if (Math.abs(heardId - expId) === 3) {
        return tolerant ? 0.20 : 0.50;
      }
      return tolerant ? 0.32 : 0.80;
    }
    // Nasal ikhfa <-> noon/meem
    if ((heardId === NASAL_ID && (expId === 26 || expId === 25)) ||
        (expId === NASAL_ID && (heardId === 26 || heardId === 25))) {
      return 0.20;
    }
    // Confusable consonants
    if (CONFUSABLE_PAIRS.has(heardId + ':' + expId)) {
      return tolerant ? 0.42 : 0.90;
    }
    // Consonant vs vowel mismatch
    if (isVowelId(heardId) !== isVowelId(expId)) {
      return 1.25;
    }
    return 1.0;
  }

  function phonemeInsDelCost(id, tolerant) {
    if (isShortVowelId(id)) return tolerant ? 0.35 : 0.75;
    if (isLongVowelId(id)) return tolerant ? 0.55 : 0.90;
    if (id === NASAL_ID) return 0.35;
    return 1.0;
  }

  /**
   * Full weighted edit similarity in [0, 1] between two phoneme sequences.
   */
  function phonemeSequenceScore(heard, expected, tolerant) {
    const m = expected.length;
    const n = heard.length;
    if (!m && !n) return 1;
    if (!m || !n) return 0;

    const dp = new Float32Array(n + 1);
    let maxWeight = 0;
    for (let i = 0; i < m; i++) maxWeight += phonemeInsDelCost(expected[i], tolerant);
    dp[0] = 0;
    for (let j = 1; j <= n; j++) dp[j] = dp[j - 1] + phonemeInsDelCost(heard[j - 1], tolerant);

    for (let i = 1; i <= m; i++) {
      let prev = dp[0];
      const delCost = phonemeInsDelCost(expected[i - 1], tolerant);
      dp[0] = prev + delCost;
      for (let j = 1; j <= n; j++) {
        const tmp = dp[j];
        const sub = prev + phonemeSubCost(heard[j - 1], expected[i - 1], tolerant);
        const del = dp[j] + delCost;
        const ins = dp[j - 1] + phonemeInsDelCost(heard[j - 1], tolerant);
        dp[j] = Math.min(sub, del, ins);
        prev = tmp;
      }
    }
    const denom = Math.max(maxWeight, 1);
    return Math.max(0, 1 - dp[n] / denom);
  }

  /**
   * Semi-global prefix match: finds the best prefix heard[0..endK] that matches
   * `expected` with minimum weighted edit distance.
   * Returns { score, endK, cost, vowelLengthDiffs, vowelQualityDiffs }.
   */
  function matchPhonemePrefix(heard, expected, tolerant, maxSlackAhead) {
    const m = expected.length;
    const avail = heard.length;
    if (!m || !avail) return { score: 0, endK: 0, cost: m, vowelLengthDiffs: 0, vowelQualityDiffs: 0 };

    const slack = maxSlackAhead !== undefined ? maxSlackAhead : Math.max(3, Math.ceil(m * 0.5));
    const n = Math.min(avail, m + slack);

    const dp = Array.from({ length: m + 1 }, () => new Float32Array(n + 1));
    const bt = Array.from({ length: m + 1 }, () => new Uint8Array(n + 1)); // 1=sub, 2=del(exp), 3=ins(heard)

    let maxWeight = 0;
    for (let i = 1; i <= m; i++) {
      const w = phonemeInsDelCost(expected[i - 1], tolerant);
      maxWeight += w;
      dp[i][0] = dp[i - 1][0] + w;
      bt[i][0] = 2;
    }
    for (let j = 1; j <= n; j++) {
      dp[0][j] = dp[0][j - 1] + phonemeInsDelCost(heard[j - 1], tolerant);
      bt[0][j] = 3;
    }

    for (let i = 1; i <= m; i++) {
      const eId = expected[i - 1];
      const delCost = phonemeInsDelCost(eId, tolerant);
      for (let j = 1; j <= n; j++) {
        const hId = heard[j - 1];
        const sub = dp[i - 1][j - 1] + phonemeSubCost(hId, eId, tolerant);
        const del = dp[i - 1][j] + delCost;
        const ins = dp[i][j - 1] + phonemeInsDelCost(hId, tolerant);
        if (sub <= del && sub <= ins) { dp[i][j] = sub; bt[i][j] = 1; }
        else if (del <= ins) { dp[i][j] = del; bt[i][j] = 2; }
        else { dp[i][j] = ins; bt[i][j] = 3; }
      }
    }

    // Pick best prefix endK in [minEnd..n]; slight tie-breaker toward length closest to m
    const minEnd = Math.max(1, Math.min(n, m - Math.max(1, Math.floor(m * 0.45))));
    let bestK = minEnd;
    let bestCost = Infinity;
    for (let k = minEnd; k <= n; k++) {
      const c = dp[m][k];
      if (c < bestCost - 1e-4 || (Math.abs(c - bestCost) <= 1e-4 && Math.abs(k - m) < Math.abs(bestK - m))) {
        bestCost = c;
        bestK = k;
      }
    }

    // Backtrace to detect vowel-length (madd) or harakah notices (purely informative)
    let vowelLengthDiffs = 0;
    let vowelQualityDiffs = 0;
    let ci = m, cj = bestK;
    while (ci > 0 || cj > 0) {
      const op = bt[ci][cj];
      if (op === 1 && ci > 0 && cj > 0) {
        const hId = heard[cj - 1], eId = expected[ci - 1];
        if (hId !== eId && isVowelId(hId) && isVowelId(eId)) {
          if (Math.abs(hId - eId) === 3) vowelLengthDiffs++;
          else vowelQualityDiffs++;
        }
        ci--; cj--;
      } else if (op === 2 && ci > 0) {
        ci--;
      } else if (cj > 0) {
        cj--;
      } else {
        break;
      }
    }

    const denom = Math.max(maxWeight, 1);
    let score = Math.max(0, 1 - bestCost / denom);

    // Dual-channel consonant-skeleton confirmation in tolerant mode:
    // If all/almost-all consonants match cleanly, phone-mic vowel glitches never block reveal!
    if (tolerant && score >= 0.52 && score < 0.85 && bestK >= 2) {
      const hCons = consonantSkeleton(heard.slice(0, bestK), true);
      const eCons = consonantSkeleton(expected, true);
      if (eCons.length >= 2 && hCons.length >= 1) {
        const cSim = phonemeSequenceScore(hCons, eCons, true);
        if ((eCons.length >= 3 && cSim >= 0.80) || (eCons.length === 2 && cSim >= 0.99)) {
          score = Math.max(score, Math.min(0.92, cSim * 0.92));
        }
      }
    }

    return { score, endK: bestK, cost: bestCost, vowelLengthDiffs, vowelQualityDiffs };
  }

  /**
   * Match a Mushaf word against all its legal TajweedFormer reference forms
   * (ibtida, wasl, waqf sukun/rawm, khilaf wajh, cross-ayah wasl).
   * Optional `nextWord` provides 2-word boundary confirmation in fast wasl!
   */
  function matchWordFormsPrefix(heard, wordObj, tolerant, nextWord) {
    const forms = (wordObj && wordObj.refForms && wordObj.refForms.length)
      ? wordObj.refForms
      : (wordObj && wordObj.refUnits && wordObj.refUnits.length ? [wordObj.refUnits] : []);
    if (!forms.length || !heard.length) {
      return { score: 0, endK: 0, form: null, vowelLengthDiffs: 0, vowelQualityDiffs: 0, nextConfirmed: false };
    }

    let best = { score: -1, endK: 0, form: forms[0], vowelLengthDiffs: 0, vowelQualityDiffs: 0, nextConfirmed: false };
    for (let f = 0; f < forms.length; f++) {
      const form = forms[f];
      if (!form || !form.length) continue;
      const res = matchPhonemePrefix(heard, form, tolerant);
      let combinedScore = res.score;
      let nextConfirmed = false;

      // If enough trailing phonemes remain, reward boundary where the next word also matches cleanly
      if (nextWord && res.endK > 0 && heard.length - res.endK >= 2) {
        const nextForms = (nextWord.refForms && nextWord.refForms.length) ? nextWord.refForms : (nextWord.refUnits ? [nextWord.refUnits] : []);
        if (nextForms.length) {
          const tail = heard.slice(res.endK);
          let bestNext = 0;
          for (let nf = 0; nf < nextForms.length; nf++) {
            const nForm = nextForms[nf];
            const probeLen = Math.min(nForm.length, tail.length);
            if (probeLen < 2) continue;
            const ns = matchPhonemePrefix(tail, nForm.slice(0, probeLen), true, 2).score;
            if (ns > bestNext) bestNext = ns;
          }
          if (bestNext >= 0.74) {
            nextConfirmed = true;
            combinedScore = Math.min(1.0, combinedScore + 0.05);
          }
        }
      }

      if (combinedScore > best.score + 1e-4 ||
          (Math.abs(combinedScore - best.score) <= 1e-4 && res.endK > best.endK && nextConfirmed)) {
        best = {
          score: combinedScore,
          rawScore: res.score,
          endK: res.endK,
          form,
          vowelLengthDiffs: res.vowelLengthDiffs,
          vowelQualityDiffs: res.vowelQualityDiffs,
          nextConfirmed
        };
      }
    }
    return best;
  }

  /**
   * Group TajweedReferenceWord[] from model.reference.words(surah, ayah) into
   * Mushaf-aligned entries (collapsing stoppableAfter===false Muqatta'ah letters),
   * and align them cleanly to the ayah's Mushaf display words.
   */
  function groupReferenceWords(refWords) {
    if (!Array.isArray(refWords) || !refWords.length) return [];
    const groups = [];
    let curUnits = [];
    let curForms = [[]];
    let curFlags = [];
    let curMadd = [];

    for (let i = 0; i < refWords.length; i++) {
      const rw = refWords[i];
      const u = Array.isArray(rw.units) ? rw.units : [];
      curUnits = curUnits.concat(u);
      if (Array.isArray(rw.flags)) curFlags = curFlags.concat(rw.flags);
      if (Array.isArray(rw.madd)) curMadd = curMadd.concat(rw.madd);

      // Deduplicate legal forms for this sub-word
      const subForms = [];
      const seen = new Set();
      const addForm = arr => {
        if (!arr || !arr.length) return;
        const k = arr.join(',');
        if (!seen.has(k)) { seen.add(k); subForms.push(arr); }
      };
      addForm(u);
      if (Array.isArray(rw.forms)) {
        for (let f = 0; f < rw.forms.length; f++) {
          if (rw.forms[f] && Array.isArray(rw.forms[f].units)) addForm(rw.forms[f].units);
        }
      }

      // Cartesian merge (bounded to 12 forms to avoid blow-up on long Muqatta'ah)
      const nextForms = [];
      const nextSeen = new Set();
      for (let a = 0; a < curForms.length && nextForms.length < 12; a++) {
        for (let b = 0; b < subForms.length && nextForms.length < 12; b++) {
          const merged = curForms[a].concat(subForms[b]);
          const k = merged.join(',');
          if (!nextSeen.has(k)) { nextSeen.add(k); nextForms.push(merged); }
        }
      }
      curForms = nextForms.length ? nextForms : [curUnits];

      if (rw.stoppableAfter !== false || i === refWords.length - 1) {
        groups.push({
          units: curUnits,
          forms: curForms,
          flags: curFlags,
          madd: curMadd
        });
        curUnits = [];
        curForms = [[]];
        curFlags = [];
        curMadd = [];
      }
    }
    return groups;
  }

  /**
   * Convert plain model.reference.units(surah, ayah) into basic group entries
   * when full reference.words() isn't fetched yet.
   */
  function unitsResultToGroups(unitsRes) {
    if (!unitsRes || !Array.isArray(unitsRes.units) || !Array.isArray(unitsRes.words)) return [];
    const map = new Map();
    for (let i = 0; i < unitsRes.units.length; i++) {
      const id = unitsRes.units[i];
      if (id === WORD_BAR_ID || id === BLANK_ID) continue;
      const wi = unitsRes.words[i];
      if (!map.has(wi)) map.set(wi, []);
      map.get(wi).push(id);
    }
    const keys = Array.from(map.keys()).sort((a, b) => a - b);
    return keys.map(k => {
      const u = map.get(k);
      return { units: u, forms: [u], flags: [], madd: [] };
    });
  }

  /**
   * Bind reference phonetic groups to an ayah's Mushaf word objects.
   * Handles 1:1 (98%+ of ayahs), 2-mushaf-to-1-ref splits (e.g. يا + أيها -> يَٰٓأَيُّهَا),
   * and 1-mushaf-to-2-ref merges cleanly without ever drifting out of sync!
   */
  function bindAyahReferenceToMushafWords(mushafWords, refGroups) {
    const M = mushafWords.length;
    if (!M) return;

    // Fallback: no reference groups available -> generate from Uthmani display text
    if (!refGroups || !refGroups.length) {
      for (let i = 0; i < M; i++) {
        const u = arabicWordToTj3Fallback(mushafWords[i].display || mushafWords[i].norm);
        mushafWords[i].refUnits = u;
        mushafWords[i].refForms = expandLegalWordForms(u.length ? [u] : [], mushafWords[i].display);
        mushafWords[i].refMeta = null;
      }
      return;
    }

    const R = refGroups.length;
    if (M === R) {
      for (let i = 0; i < M; i++) {
        mushafWords[i].refUnits = refGroups[i].units;
        mushafWords[i].refForms = expandLegalWordForms(refGroups[i].forms, mushafWords[i].display);
        mushafWords[i].refMeta = { flags: refGroups[i].flags, madd: refGroups[i].madd };
      }
      return;
    }

    // M !== R: align using consonant skeleton DP allowing 1:1, 2:1 (split ref), 1:2 (merge ref)
    const mFallback = mushafWords.map(w => arabicWordToTj3Fallback(w.display || w.norm));
    const mSkel = mFallback.map(u => consonantSkeleton(u, false));
    const rSkel = refGroups.map(g => consonantSkeleton(g.units, false));

    const simSkel = (a, b) => phonemeSequenceScore(a, b, true);

    const NEG = -1e9;
    const dp = Array.from({ length: M + 1 }, () => new Float32Array(R + 1).fill(NEG));
    const ptr = Array.from({ length: M + 1 }, () => new Uint8Array(R + 1)); // 1=1:1, 2=2m:1r, 3=1m:2r, 4=skip m, 5=skip r
    dp[0][0] = 0;

    for (let i = 0; i <= M; i++) {
      for (let j = 0; j <= R; j++) {
        const cur = dp[i][j];
        if (cur <= NEG / 2) continue;
        // 1:1
        if (i < M && j < R) {
          const val = cur + simSkel(mSkel[i], rSkel[j]);
          if (val > dp[i + 1][j + 1]) { dp[i + 1][j + 1] = val; ptr[i + 1][j + 1] = 1; }
        }
        // 2 Mushaf words -> 1 Ref group (e.g. يا + أيها <-> يَٰٓأَيُّهَا)
        if (i + 1 < M && j < R) {
          const val = cur + simSkel(mSkel[i].concat(mSkel[i + 1]), rSkel[j]) * 1.95;
          if (val > dp[i + 2][j + 1]) { dp[i + 2][j + 1] = val; ptr[i + 2][j + 1] = 2; }
        }
        // 1 Mushaf word -> 2 Ref groups (e.g. Muqatta'ah split without stoppableAfter)
        if (i < M && j + 1 < R) {
          const val = cur + simSkel(mSkel[i], rSkel[j].concat(rSkel[j + 1])) * 1.95;
          if (val > dp[i + 1][j + 2]) { dp[i + 1][j + 2] = val; ptr[i + 1][j + 2] = 3; }
        }
        // Skip fallback (penalized)
        if (i < M && cur - 0.5 > dp[i + 1][j]) { dp[i + 1][j] = cur - 0.5; ptr[i + 1][j] = 4; }
        if (j < R && cur - 0.5 > dp[i][j + 1]) { dp[i][j + 1] = cur - 0.5; ptr[i][j + 1] = 5; }
      }
    }

    // Backtrace
    let i = M, j = R;
    while (i > 0 || j > 0) {
      const p = ptr[i][j];
      if (p === 1) {
        mushafWords[i - 1].refUnits = refGroups[j - 1].units;
        mushafWords[i - 1].refForms = expandLegalWordForms(refGroups[j - 1].forms, mushafWords[i - 1].display);
        mushafWords[i - 1].refMeta = { flags: refGroups[j - 1].flags, madd: refGroups[j - 1].madd };
        i--; j--;
      } else if (p === 2) {
        // Split 1 ref group proportionally across 2 Mushaf words using first word's fallback length
        const g = refGroups[j - 1];
        const splitAt = Math.min(Math.max(1, mFallback[i - 2].length), Math.max(1, g.units.length - 1));
        const u1 = g.units.slice(0, splitAt);
        const u2 = g.units.slice(splitAt);
        mushafWords[i - 2].refUnits = u1;
        mushafWords[i - 2].refForms = expandLegalWordForms([u1], mushafWords[i - 2].display);
        mushafWords[i - 2].refMeta = null;
        mushafWords[i - 1].refUnits = u2;
        const secondForms = g.forms
          .map(f => f.length > splitAt ? f.slice(splitAt) : u2)
          .filter(f => f.length > 0);
        mushafWords[i - 1].refForms = expandLegalWordForms(secondForms.length ? secondForms : [u2], mushafWords[i - 1].display);
        mushafWords[i - 1].refMeta = { flags: g.flags, madd: g.madd };
        i -= 2; j--;
      } else if (p === 3) {
        // Merge 2 ref groups into 1 Mushaf word
        const g1 = refGroups[j - 2], g2 = refGroups[j - 1];
        const mergedU = g1.units.concat(g2.units);
        const mergedForms = [];
        const seen = new Set();
        for (let a = 0; a < Math.min(4, g1.forms.length); a++) {
          for (let b = 0; b < Math.min(4, g2.forms.length); b++) {
            const mf = g1.forms[a].concat(g2.forms[b]);
            const k = mf.join(',');
            if (!seen.has(k)) { seen.add(k); mergedForms.push(mf); }
          }
        }
        mushafWords[i - 1].refUnits = mergedU;
        mushafWords[i - 1].refForms = expandLegalWordForms(mergedForms.length ? mergedForms : [mergedU], mushafWords[i - 1].display);
        mushafWords[i - 1].refMeta = { flags: g1.flags.concat(g2.flags), madd: g1.madd.concat(g2.madd) };
        i--; j -= 2;
      } else if (p === 4) {
        const u = mFallback[i - 1];
        mushafWords[i - 1].refUnits = u;
        mushafWords[i - 1].refForms = expandLegalWordForms(u.length ? [u] : [], mushafWords[i - 1].display);
        mushafWords[i - 1].refMeta = null;
        i--;
      } else {
        j--;
      }
    }
  }

  // ==========================================================================
  // 3. REAL-TIME HIDDEN MUSHAF STREAM ALIGNER (STATEFUL PER SESSION)
  // ==========================================================================

  // Letters that assimilate a preceding sakin noon (يرملون) in connected wasl
  const YARMALOON_IDS = new Set([29, 11, 25, 24, 28, 26]);

  /**
   * Creates a stateful phoneme-stream tracker for a Hidden Mushaf session.
   * Pure logic (no DOM) so it can be unit-tested thoroughly in Node.js!
   */
  function createMushafStreamTracker(options) {
    const words = options.words || [];
    let cursor = options.initialCursor || 0;
    const errorMode = options.errorMode || 'strict'; // 'strict' | 'flow'
    let tolerant = options.tolerant !== false;
    const allowIntroSkip = !!options.allowIntroSkip;
    const firstWordIsBasmala = !!(words[0] && words[0].norm === 'بسم');

    let streamPos = 0;           // number of non-bar heard phonemes consumed
    let lastHeardLen = 0;        // last total non-bar phoneme count observed
    let introDone = !allowIntroSkip;
    let lastErrorPos = -1;       // prevents repeated errors on same span
    let lastAlertAtMs = 0;       // cooldown timestamp (ms) preventing rapid error cascades
    let lastAlertCursor = -1;
    let silenceSinceMs = null;

    const ALERT_COOLDOWN_MS = 1400;

    function getThresholds() {
      return tolerant
        ? { reveal: 0.68, settledReveal: 0.64, lookahead: 0.74, repeat: 0.76 }
        : { reveal: 0.80, settledReveal: 0.76, lookahead: 0.82, repeat: 0.82 };
    }

    function getWordForms(wordObj) {
      if (!wordObj) return [];
      if (wordObj.refForms && wordObj.refForms.length) return wordObj.refForms;
      if (wordObj.refUnits && wordObj.refUnits.length) return [wordObj.refUnits];
      return [];
    }

    function advanceCursorSkipFirstShown() {
      cursor++;
      while (cursor < words.length && words[cursor].status === 'first-shown') {
        cursor++;
      }
    }

    /**
     * Feed the cumulative decoded tokens from a TajweedFormer chunk (or test stream).
     * Returns an array of actions for the UI to execute in order:
     *   - { type: 'intro_in_progress', message }
     *   - { type: 'intro_skipped', message }
     *   - { type: 'reveal', idx, heardArabic, tajweedTip }
     *   - { type: 'soft_warn', idx, heardArabic }
     *   - { type: 'strict_error', idx, heardArabic, skippedHint, countError }
     *   - { type: 'flow_skip', skippedIndices, revealIdx, heardArabic }
     *   - { type: 'flow_error', idx, heardArabic }
     *   - { type: 'heard_preview', text }
     *   - { type: 'done' }
     */
    function feedDecoded(decoded, meta) {
      const actions = [];
      if (cursor >= words.length) return actions;

      const rawTokens = (decoded && Array.isArray(decoded.tokens)) ? decoded.tokens : [];
      const rawSettled = (decoded && typeof decoded.settled === 'number') ? decoded.settled : rawTokens.length;
      const isFinal = !!(decoded && decoded.isFinal) || !!(meta && meta.forceFlush);
      const isSilent = !!(meta && meta.isSilent);
      const nowMs = (meta && typeof meta.nowMs === 'number') ? meta.nowMs : Date.now();

      // Extract continuous non-bar phoneme stream, settled length, and word-boundary positions
      const heard = [];
      const wordStarts = new Set([0]);
      let settledPhonemes = 0;
      for (let i = 0; i < rawTokens.length; i++) {
        const id = typeof rawTokens[i] === 'number' ? rawTokens[i] : rawTokens[i].id;
        if (id === WORD_BAR_ID) {
          wordStarts.add(heard.length);
          continue;
        }
        if (id === BLANK_ID || id === FOREIGN_ID) continue;
        heard.push(id);
        if (i < rawSettled) settledPhonemes++;
      }
      if (isFinal) settledPhonemes = heard.length;
      lastHeardLen = heard.length;

      // Helper 1: Match word at offset 0 or small leading slip (1..4)
      function matchWithSlip(avail, wordObj, isTol, nextW) {
        const base = matchWordFormsPrefix(avail, wordObj, isTol, nextW);
        if (base.score >= 0.84) return { ...base, slip: 0 };

        const wForms = getWordForms(wordObj);
        const minWLen = wForms.length ? Math.min(...wForms.map(f => f.length)) : 4;
        const hasWordBars = wordStarts.size > 1;

        let best = { ...base, slip: 0 };
        const maxSlip = Math.min(4, Math.max(0, avail.length - 2));
        for (let slip = 1; slip <= maxSlip; slip++) {
          const isBar = wordStarts.has(streamPos + slip);
          const penalty = isBar ? 0.01 : 0.025 * slip;
          const cand = matchWordFormsPrefix(avail.slice(slip), wordObj, isTol, nextW);
          // Guard short words (<=3 phonemes) from matching mid-word substrings inside a wrong word
          if (minWLen <= 3 && !cand.nextConfirmed) {
            const endPos = streamPos + slip + cand.endK;
            const endAtBarOrEnd = (endPos >= heard.length - 1) || wordStarts.has(endPos);
            if (hasWordBars ? (!isBar || !endAtBarOrEnd) : (slip > 1)) continue;
          }
          const adj = cand.score - penalty;
          if (cand.score >= (isTol ? 0.76 : 0.82) && adj > best.score + 0.03) {
            best = { ...cand, score: adj, rawScore: cand.score, slip, endK: slip + cand.endK };
          }
        }
        return best;
      }

      // Helper 2: Full-Window + Tail Snap — rescues stuck words when user retries after stale phonemes!
      function matchInWindow(avail, wordObj, isTol, nextW, minThreshold, minWordLen) {
        const near = matchWithSlip(avail, wordObj, isTol, nextW);
        if (near.score >= minThreshold && near.endK > 0) return near;

        if (avail.length <= 4) return near;
        const winStart = Math.max(5, avail.length - 45);
        const minTail = Math.max(2, Math.floor(minWordLen * 0.65));
        const maxOff = avail.length - minTail;
        if (maxOff < winStart) return near;

        // Build deduplicated candidate offsets: all word boundaries in window + recent tail offsets
        const offsets = [];
        const seenOff = new Set();
        const addOff = o => {
          if (o >= winStart && o <= maxOff && !seenOff.has(o)) {
            seenOff.add(o);
            offsets.push(o);
          }
        };
        for (let o = winStart; o <= maxOff; o++) {
          if (wordStarts.has(streamPos + o)) addOff(o);
        }
        // Also probe the tail densely (last ~18 phonemes) so continuous wasl retries without word bars snap cleanly
        const denseFrom = Math.max(winStart, maxOff - 18);
        for (let o = denseFrom; o <= maxOff; o++) addOff(o);

        const snapFloor = Math.max(minThreshold + 0.04, isTol ? 0.74 : 0.84);
        let bestSnap = null;
        for (let idx = 0; idx < offsets.length; idx++) {
          const off = offsets[idx];
          const isBar = wordStarts.has(streamPos + off);
          const cand = matchWordFormsPrefix(avail.slice(off), wordObj, isTol, nextW);
          if (cand.score < snapFloor || cand.endK < 2) continue;

          // Guard short words (<=3 phonemes) from falsely matching a random substring mid-word
          if (minWordLen <= 3 && !cand.nextConfirmed) {
            const endAtBarOrEnd = (off + cand.endK >= avail.length - 1) || wordStarts.has(streamPos + off + cand.endK);
            if (!isBar || !endAtBarOrEnd) continue;
          } else if (minWordLen <= 3 && !isBar && !cand.nextConfirmed) {
            continue;
          }

          if (!bestSnap || cand.score > bestSnap.score + 0.02 ||
              (Math.abs(cand.score - bestSnap.score) <= 0.02 && off > bestSnap.slip)) {
            bestSnap = { ...cand, slip: off, endK: off + cand.endK, snapped: true };
          }
        }
        return bestSnap || near;
      }

      // Helper 3: 2-Word Wasl Fusion Rescue (e.g. مِنْ رَبِّهِمْ / فِي قُلُوبِهِمْ / هُدًى لِّلْمُتَّقِينَ)
      function matchTwoWordFusion(avail, w1, w2, isTol) {
        if (!w1 || !w2 || w2.status === 'first-shown') return null;
        const f1List = getWordForms(w1).slice(0, 3);
        const f2List = getWordForms(w2).slice(0, 3);
        if (!f1List.length || !f2List.length) return null;

        // Prevent mistaking a skipped w1 (where w2 sits cleanly at offset 0) for a 2-word fusion!
        const w2AtZero = matchWordFormsPrefix(avail, w2, isTol, null);
        const w2MaxLen = Math.max(...f2List.map(f => f.length));
        if (w2AtZero.score >= (isTol ? 0.78 : 0.84) && w2AtZero.endK <= w2MaxLen + 2) {
          return null;
        }

        const fusedThreshold = isTol ? 0.72 : 0.82;
        let best = null;
        const maxSlip = Math.min(3, Math.max(0, avail.length - 4));
        for (let slip = 0; slip <= maxSlip; slip++) {
          const slice = slip ? avail.slice(slip) : avail;
          for (let a = 0; a < f1List.length; a++) {
            const f1 = f1List[a];
            for (let b = 0; b < f2List.length; b++) {
              const f2 = f2List[b];
              const candidates = [f1.concat(f2)];
              // Idgham: drop trailing noon/nasal of w1 before yarmaloon letter of w2
              if (f1.length >= 2 && (f1[f1.length - 1] === 26 || f1[f1.length - 1] === NASAL_ID) && YARMALOON_IDS.has(f2[0])) {
                candidates.push(f1.slice(0, -1).concat(f2));
              }
              for (let c = 0; c < candidates.length; c++) {
                const fused = candidates[c];
                if (slice.length < Math.floor(fused.length * 0.72)) continue;
                const res = matchPhonemePrefix(slice, fused, isTol);
                const adj = res.score - (slip * 0.025);
                if (adj >= fusedThreshold && res.endK >= Math.max(4, Math.floor(fused.length * 0.72))) {
                  if (!best || adj > best.score) {
                    const splitEst = Math.max(1, Math.min(res.endK - 1, Math.round((res.endK * f1.length) / fused.length)));
                    best = {
                      score: adj,
                      slip,
                      endK: slip + res.endK,
                      splitAt: slip + splitEst
                    };
                  }
                }
              }
            }
          }
        }
        return best;
      }

      // Keep UI preview readable with word spaces preserved (last ~26 phonemes in Arabic)
      if (heard.length > streamPos) {
        const previewIds = [];
        let pCount = 0;
        const startPhoneme = Math.max(streamPos, heard.length - 26);
        for (let i = 0; i < rawTokens.length; i++) {
          const id = typeof rawTokens[i] === 'number' ? rawTokens[i] : rawTokens[i].id;
          if (id === BLANK_ID || id === FOREIGN_ID) continue;
          if (id === WORD_BAR_ID) {
            if (previewIds.length) previewIds.push(WORD_BAR_ID);
            continue;
          }
          if (pCount >= startPhoneme) previewIds.push(id);
          pCount++;
        }
        const previewText = tj3ToReadableArabic(previewIds);
        if (previewText) actions.push({ type: 'heard_preview', text: previewText });
      }

      if (heard.length <= streamPos) return actions;

      const th = getThresholds();
      let guard = 0;

      while (cursor < words.length && streamPos < heard.length && guard++ < 25) {
        const avail = heard.slice(streamPos);
        const settledAvail = Math.max(0, settledPhonemes - streamPos);

        // 0) Skip Isti'adha / Basmala at the start of a surah (including mid-phrase prefix hold!)
        if (!introDone && cursor <= 1 && avail.length >= 4) {
          const maxIntroIdx = firstWordIsBasmala ? 2 : INTRO_PHONEME_SEQS.length;
          let introMatched = null;
          let introPrefixHold = false;

          for (let s = 0; s < maxIntroIdx; s++) {
            const seq = INTRO_PHONEME_SEQS[s];
            if (avail.length + 3 >= seq.length) {
              const res = matchPhonemePrefix(avail, seq, true, 5);
              if (res.score >= 0.70 && res.endK >= Math.floor(seq.length * 0.70)) {
                if (!introMatched || res.score > introMatched.score) introMatched = res;
              }
            } else if (!isFinal) {
              // Check if learner is currently mid-way through Isti'adha or Basmala
              const prefLen = Math.min(seq.length, avail.length);
              const pref = seq.slice(0, prefLen);
              const pRes = matchPhonemePrefix(avail, pref, true, 2);
              const hCons = consonantSkeleton(avail.slice(0, pRes.endK || avail.length), true);
              const eCons = consonantSkeleton(pref, true);
              const cSim = (hCons.length && eCons.length) ? phonemeSequenceScore(hCons, eCons, true) : 0;
              if (pRes.score >= 0.76 && cSim >= 0.75) {
                introPrefixHold = true;
              }
            }
          }

          if (introMatched) {
            streamPos += introMatched.endK;
            actions.push({ type: 'intro_skipped', message: 'تقبّل الله — ابدأ بأول آية الآن...' });
            continue;
          }
          if (introPrefixHold) {
            // Only hold if avail doesn't already clearly match word 0 itself
            const directW0 = matchWordFormsPrefix(avail, words[cursor], tolerant, words[cursor + 1] || null);
            if (directW0.score < th.reveal) {
              actions.push({ type: 'intro_in_progress', message: 'تقبّل الله — أكمل الاستعاذة/البسملة ثم ابدأ بأول آية...' });
              break;
            }
          }
        }

        const target = words[cursor];
        const nextWord = cursor + 1 < words.length ? words[cursor + 1] : null;
        const tForms = getWordForms(target);
        const minFormLen = tForms.length ? Math.min(...tForms.map(f => f.length)) : 2;
        const maxFormLen = tForms.length ? Math.max(...tForms.map(f => f.length)) : 4;

        // Wait until enough phonemes have arrived to reasonably cover this word
        const minNeeded = Math.max(2, Math.floor(minFormLen * 0.62));
        if (avail.length < minNeeded && !isFinal && !isSilent) {
          break;
        }

        // 1) Primary match + Full-Window/Tail Snap against all legal forms of the current expected word
        const effectiveThreshold = (settledAvail >= minNeeded || isFinal || isSilent) ? th.settledReveal : th.reveal;
        const m = matchInWindow(avail, target, tolerant, nextWord, effectiveThreshold, minFormLen);
        const instantExact = m.score >= 0.88 && m.endK <= settledAvail + 1;
        const enoughForLiveReveal = (m.endK <= settledAvail) || instantExact || m.nextConfirmed || m.snapped || isFinal || isSilent || (avail.length >= m.endK + 2);
        const passThreshold = (m.endK <= settledAvail || isFinal || isSilent) ? th.settledReveal : th.reveal;

        if (m.score >= passThreshold && m.endK > 0 && enoughForLiveReveal) {
          introDone = true;
          const consumedSlice = avail.slice(m.slip || 0, m.endK);
          const heardArabic = tj3ToReadableArabic(consumedSlice);
          let tajweedTip = null;
          if (m.vowelLengthDiffs > 0 && target.refMeta && target.refMeta.madd && target.refMeta.madd.length) {
            tajweedTip = 'ملاحظة مدّ خفيفة';
          } else if (m.vowelQualityDiffs > 0 && !tolerant) {
            tajweedTip = 'انتبه للتشكيل';
          }

          target.status = 'revealed';
          target.heard = heardArabic;
          target.hadStrictError = false;
          actions.push({ type: 'reveal', idx: cursor, heardArabic, tajweedTip, score: m.score });
          streamPos += m.endK;
          lastErrorPos = -1;
          lastAlertAtMs = 0;
          advanceCursorSkipFirstShown();
          if (cursor >= words.length) {
            actions.push({ type: 'done' });
            break;
          }
          continue;
        }

        // 1b) 2-Word Wasl Fusion Rescue (assimilated/merged adjacent words like مِنْ رَبِّهِمْ)
        if (nextWord && avail.length >= minNeeded + 2) {
          const fused = matchTwoWordFusion(avail, target, nextWord, tolerant);
          if (fused && (fused.endK <= settledAvail + 1 || isFinal || isSilent || avail.length >= fused.endK + 2)) {
            introDone = true;
            const h1 = tj3ToReadableArabic(avail.slice(fused.slip, fused.splitAt));
            const h2 = tj3ToReadableArabic(avail.slice(fused.splitAt, fused.endK));
            target.status = 'revealed';
            target.heard = h1;
            target.hadStrictError = false;
            actions.push({ type: 'reveal', idx: cursor, heardArabic: h1, tajweedTip: null, score: fused.score });
            advanceCursorSkipFirstShown();
            if (cursor < words.length && words[cursor] === nextWord) {
              nextWord.status = 'revealed';
              nextWord.heard = h2;
              nextWord.hadStrictError = false;
              actions.push({ type: 'reveal', idx: cursor, heardArabic: h2, tajweedTip: null, score: fused.score });
              advanceCursorSkipFirstShown();
            }
            streamPos += fused.endK;
            lastErrorPos = -1;
            lastAlertAtMs = 0;
            if (cursor >= words.length) {
              actions.push({ type: 'done' });
              break;
            }
            continue;
          }
        }

        // If the learner might still be pronouncing this word, wait for more audio!
        const excessPad = !tolerant
          ? 2
          : (m.score < 0.38 ? 3 : (errorMode === 'strict' ? 5 : 4));
        const hasExcessPhonemes = settledAvail >= maxFormLen + excessPad;
        const canJudgeMismatch = isFinal || (isSilent && avail.length >= minNeeded) || hasExcessPhonemes;
        if (!canJudgeMismatch) break;

        // 2) Echo / Momentum-Restart Guard: did learner repeat any of the last 4 revealed words?
        let repeated = false;
        const lookBackFrom = Math.max(0, cursor - 4);
        for (let b = cursor - 1; b >= lookBackFrom; b--) {
          const prevWord = words[b];
          if (!prevWord || prevWord.status === 'hidden') continue;
          const rep = matchWithSlip(avail, prevWord, true, words[b + 1] || null);
          if (rep.score >= th.repeat && rep.endK >= 2) {
            streamPos += rep.endK;
            repeated = true;
            break;
          }
        }
        if (repeated) continue;

        // 2b) Short-Word Swallowed Rescue (tolerant mode):
        // If target is a short particle (<=4 phonemes) clipped by mobile mic, and next 2 words confirm cleanly
        if (tolerant && minFormLen <= 4 && cursor + 2 < words.length &&
            nextWord && nextWord.status === 'hidden') {
          const w2 = words[cursor + 2];
          const nm = matchWithSlip(avail, nextWord, true, w2);
          const hasLeadingAudio = nm.slip >= 1 || (minFormLen <= 3 && errorMode === 'strict');
          if (nm.score >= 0.78 && nm.endK >= 2 && hasLeadingAudio) {
            const afterNext = avail.slice(nm.endK);
            const w2m = afterNext.length >= 2 ? matchWordFormsPrefix(afterNext, w2, true, words[cursor + 3] || null) : { score: 0 };
            if (w2m.score >= 0.74) {
              introDone = true;
              const h1 = nm.slip > 0 ? tj3ToReadableArabic(avail.slice(0, nm.slip)) : '';
              const h2 = tj3ToReadableArabic(avail.slice(nm.slip, nm.endK));
              target.status = 'revealed';
              target.heard = h1;
              target.hadStrictError = false;
              actions.push({ type: 'reveal', idx: cursor, heardArabic: h1, tajweedTip: null, score: 0.75 });
              advanceCursorSkipFirstShown();
              if (cursor < words.length && words[cursor] === nextWord) {
                nextWord.status = 'revealed';
                nextWord.heard = h2;
                nextWord.hadStrictError = false;
                actions.push({ type: 'reveal', idx: cursor, heardArabic: h2, tajweedTip: null, score: nm.score });
                advanceCursorSkipFirstShown();
              }
              streamPos += nm.endK;
              lastErrorPos = -1;
              lastAlertAtMs = 0;
              if (cursor >= words.length) {
                actions.push({ type: 'done' });
                break;
              }
              continue;
            }
          }
        }

        // Prevent re-flagging the exact same stream position on subsequent silent chunks
        if (lastErrorPos === streamPos && !isFinal) break;

        // 3) Check lookahead (did the learner skip 1..5 words?)
        let foundAhead = -1;
        let aheadMatch = null;
        const maxLook = errorMode === 'flow' ? 5 : 2;
        for (let k = 1; k <= maxLook && cursor + k < words.length; k++) {
          const cand = words[cursor + k];
          const lm = matchWithSlip(avail, cand, tolerant, words[cursor + k + 1] || null);
          if (lm.score >= th.lookahead && lm.endK >= 2) {
            foundAhead = k;
            aheadMatch = lm;
            break;
          }
        }

        // Determine clean error span: prefer the next word boundary if available
        let nextBarSpan = -1;
        for (let posCheck = streamPos + 2; posCheck <= Math.min(heard.length, streamPos + maxFormLen + 4); posCheck++) {
          if (wordStarts.has(posCheck)) { nextBarSpan = posCheck - streamPos; break; }
        }
        const spanLen = nextBarSpan > 0
          ? nextBarSpan
          : Math.min(avail.length, Math.max(2, maxFormLen));
        const heardArabic = tj3ToReadableArabic(avail.slice(0, spanLen));

        if (errorMode === 'strict') {
          introDone = true;
          // Anti-cascade cooldown: don't spam errors on the same stuck word within 1.4s
          if (!isFinal && lastAlertCursor === cursor && lastAlertAtMs > 0 && (nowMs - lastAlertAtMs) < ALERT_COOLDOWN_MS) {
            streamPos = heard.length;
            break;
          }

          lastErrorPos = streamPos;
          lastAlertAtMs = nowMs;
          lastAlertCursor = cursor;
          target.attempts = (target.attempts || 0) + 1;

          // Flush ALL stale buffered phonemes cleanly so the learner's immediate retry starts at offset 0!
          streamPos = heard.length;

          if (tolerant && target.attempts === 1 && foundAhead < 0) {
            actions.push({ type: 'soft_warn', idx: cursor, heardArabic });
          } else {
            const firstTimeErr = !target.errorCounted;
            target.errorCounted = true;
            target.hadStrictError = true;
            actions.push({
              type: 'strict_error',
              idx: cursor,
              heardArabic,
              skippedHint: foundAhead > 0,
              countError: firstTimeErr
            });
          }
          break; // Hold cursor in strict mode
        } else {
          // Flow mode
          introDone = true;
          if (foundAhead > 0 && aheadMatch) {
            const skippedIndices = [];
            for (let step = 0; step < foundAhead; step++) {
              words[cursor].status = 'error';
              words[cursor].heard = 'ناقصة';
              skippedIndices.push(cursor);
              advanceCursorSkipFirstShown();
              if (cursor >= words.length) break;
            }
            let revealIdx = -1;
            const aheadHeard = tj3ToReadableArabic(avail.slice(aheadMatch.slip || 0, aheadMatch.endK));
            if (cursor < words.length) {
              revealIdx = cursor;
              words[cursor].status = 'revealed';
              words[cursor].heard = aheadHeard;
              advanceCursorSkipFirstShown();
            }
            streamPos += Math.max(1, aheadMatch.endK);
            actions.push({ type: 'flow_skip', skippedIndices, revealIdx, heardArabic: aheadHeard });
            if (cursor >= words.length) { actions.push({ type: 'done' }); break; }
            continue;
          } else {
            words[cursor].status = 'error';
            words[cursor].heard = heardArabic;
            const errIdx = cursor;
            advanceCursorSkipFirstShown();
            streamPos += Math.max(1, spanLen);
            actions.push({ type: 'flow_error', idx: errIdx, heardArabic });
            if (cursor >= words.length) { actions.push({ type: 'done' }); break; }
            continue;
          }
        }
      }

      return actions;
    }

    return {
      feedDecoded,
      setCursor(newCursor) {
        cursor = newCursor;
        lastErrorPos = -1;
        lastAlertAtMs = 0;
        lastAlertCursor = -1;
      },
      setTolerant(val) { tolerant = !!val; },
      skipPendingStream(decoded) {
        if (decoded && Array.isArray(decoded.tokens)) {
          let count = 0;
          for (let i = 0; i < decoded.tokens.length; i++) {
            const id = typeof decoded.tokens[i] === 'number' ? decoded.tokens[i] : decoded.tokens[i].id;
            if (id !== BLANK_ID && id !== WORD_BAR_ID && id !== FOREIGN_ID) count++;
          }
          streamPos = Math.max(count, lastHeardLen);
        } else {
          streamPos = lastHeardLen;
        }
        lastErrorPos = -1;
        lastAlertAtMs = 0;
      },
      resetStream() {
        streamPos = 0;
        lastHeardLen = 0;
        lastErrorPos = -1;
        lastAlertAtMs = 0;
        lastAlertCursor = -1;
      },
      getState() {
        return { cursor, streamPos, introDone, silenceSinceMs };
      }
    };
  }

  // ==========================================================================
  // 4. FULL-PASSAGE EXAM EVALUATOR (FOR RECITE_NEXT / RECITE_RANGE)
  // ==========================================================================

  /**
   * Aligns a full TajweedFormer heard phoneme sequence against expected words
   * (each with refUnits / refForms / display / norm) and returns the exact same
   * `{ accuracy, tokens, matchedCount, closeCount, total, heardClean }` shape
   * used by `compareRecitation`!
   */
  function comparePhoneticRecitation(expectedWords, decoded) {
    const rawTokens = (decoded && Array.isArray(decoded.tokens)) ? decoded.tokens : [];
    const heard = [];
    for (let i = 0; i < rawTokens.length; i++) {
      const id = typeof rawTokens[i] === 'number' ? rawTokens[i] : rawTokens[i].id;
      if (id !== BLANK_ID && id !== WORD_BAR_ID && id !== FOREIGN_ID) heard.push(id);
    }

    const m = expectedWords.length;
    if (!m) return { accuracy: 0, tokens: [], matchedCount: 0, closeCount: 0, total: 0, heardClean: '' };

    // Skip leading Isti'adha / Basmala if student began with it
    let pos = 0;
    for (let pass = 0; pass < 2; pass++) {
      const avail = heard.slice(pos);
      let cut = 0;
      for (let s = 0; s < INTRO_PHONEME_SEQS.length; s++) {
        const seq = INTRO_PHONEME_SEQS[s];
        if (avail.length + 3 < seq.length) continue;
        const r = matchPhonemePrefix(avail, seq, true, 5);
        if (r.score >= 0.72 && r.endK >= Math.floor(seq.length * 0.7)) {
          cut = Math.max(cut, r.endK);
        }
      }
      if (cut > 0) pos += cut;
      else break;
    }

    let matched = 0;
    let close = 0;
    const tokens = [];

    for (let wi = 0; wi < m; wi++) {
      const w = expectedWords[wi];
      const nextW = wi + 1 < m ? expectedWords[wi + 1] : null;
      let avail = heard.slice(pos);
      if (!avail.length) {
        tokens.push({ word: w.display, clean: w.norm, heard: null, status: 'miss' });
        continue;
      }

      // Skip repeated previous words if learner restarted for momentum (e.g. "قل هو ... هو الله أحد")
      for (let repGuard = 0; repGuard < 3 && wi > 0 && avail.length >= 2; repGuard++) {
        const directCheck = matchWordFormsPrefix(avail, w, true, nextW);
        if (directCheck.score >= 0.80) break;
        let jumped = false;
        for (let b = wi - 1; b >= Math.max(0, wi - 3); b--) {
          const rep = matchWordFormsPrefix(avail, expectedWords[b], true, expectedWords[b + 1] || null);
          if (rep.score >= 0.82 && rep.endK >= 2) {
            pos += rep.endK;
            avail = heard.slice(pos);
            jumped = true;
            break;
          }
        }
        if (!jumped) break;
      }

      if (!avail.length) {
        tokens.push({ word: w.display, clean: w.norm, heard: null, status: 'miss' });
        continue;
      }

      // Match at offset 0 or small slip (1..6) if a stray phoneme/filler precedes the word
      let direct = { ...matchWordFormsPrefix(avail, w, true, nextW), slip: 0 };
      if (direct.score < 0.80) {
        const maxSlip = Math.min(6, Math.max(0, avail.length - 2));
        for (let slip = 1; slip <= maxSlip; slip++) {
          const cand = matchWordFormsPrefix(avail.slice(slip), w, true, nextW);
          if (cand.score >= 0.80 && cand.score - 0.02 * slip > direct.score + 0.04) {
            direct = { ...cand, slip, endK: slip + cand.endK };
          }
        }
      }

      if (direct.score >= 0.76 && direct.endK > 0) {
        matched++;
        tokens.push({
          word: w.display,
          clean: w.norm,
          heard: tj3ToReadableArabic(avail.slice(direct.slip || 0, direct.endK)),
          status: 'match'
        });
        pos += direct.endK;
      } else if (direct.score >= 0.58 && direct.endK > 0) {
        close++;
        tokens.push({
          word: w.display,
          clean: w.norm,
          heard: tj3ToReadableArabic(avail.slice(direct.slip || 0, direct.endK)),
          status: 'close'
        });
        pos += direct.endK;
      } else {
        // Check if current heard audio actually belongs to a later word (meaning w was skipped)
        let skipped = false;
        for (let k = 1; k <= 3 && wi + k < m; k++) {
          const lm = matchWordFormsPrefix(avail, expectedWords[wi + k], true, expectedWords[wi + k + 1] || null);
          if (lm.score >= 0.82) { skipped = true; break; }
        }
        if (skipped) {
          tokens.push({ word: w.display, clean: w.norm, heard: null, status: 'miss' });
        } else {
          const expLen = w.refUnits ? w.refUnits.length : 4;
          const take = Math.min(avail.length, Math.max(2, expLen));
          tokens.push({
            word: w.display,
            clean: w.norm,
            heard: tj3ToReadableArabic(avail.slice(0, take)),
            status: 'miss'
          });
          pos += take;
        }
      }
    }

    const accuracy = Math.round(((matched + close * 0.7) / m) * 100);
    const heardClean = tj3ToReadableArabic(heard);
    return { accuracy, tokens, matchedCount: matched, closeCount: close, total: m, heardClean };
  }

  // ==========================================================================
  // 5. PCM FLOAT32 -> WAV BLOB ENCODER (ZERO-CONTENTION AUDIO REPLAY)
  // ==========================================================================

  function encodeFloat32ChunksToWavBlob(chunks, sampleRate) {
    let totalSamples = 0;
    for (let i = 0; i < chunks.length; i++) totalSamples += chunks[i].length;
    if (!totalSamples || !sampleRate) return null;

    const buffer = new ArrayBuffer(44 + totalSamples * 2);
    const view = new DataView(buffer);
    const writeStr = (off, s) => { for (let i = 0; i < s.length; i++) view.setUint8(off + i, s.charCodeAt(i)); };

    writeStr(0, 'RIFF');
    view.setUint32(4, 36 + totalSamples * 2, true);
    writeStr(8, 'WAVE');
    writeStr(12, 'fmt ');
    view.setUint32(16, 16, true);
    view.setUint16(20, 1, true); // PCM
    view.setUint16(22, 1, true); // mono
    view.setUint32(24, sampleRate, true);
    view.setUint32(28, sampleRate * 2, true);
    view.setUint16(32, 2, true);
    view.setUint16(34, 16, true);
    writeStr(36, 'data');
    view.setUint32(40, totalSamples * 2, true);

    let offset = 44;
    for (let c = 0; c < chunks.length; c++) {
      const ch = chunks[c];
      for (let i = 0; i < ch.length; i++) {
        const s = Math.max(-1, Math.min(1, ch[i]));
        view.setInt16(offset, s < 0 ? s * 0x8000 : s * 0x7FFF, true);
        offset += 2;
      }
    }
    return new Blob([buffer], { type: 'audio/wav' });
  }

  // ==========================================================================
  // 6. BROWSER SDK MANAGER (CLIENT, MODEL, REFERENCE, MICROPHONE & WAVEFORM)
  // ==========================================================================

  function createBrowserManager() {
    let client = null;
    let model = null;
    let activeKey = null;
    let refReady = false;
    let initPromise = null;
    let urlBootstrapped = false;
    let prepEpoch = 0;
    const refCache = new Map(); // "surah:ayah" -> grouped ref array

    function getSavedKey() {
      try {
        // Allow 1-tap key configuration via ?qlkey=qlk_v1_... (saved & stripped from URL immediately)
        if (typeof window !== 'undefined' && window.location && window.location.search) {
          const params = new URLSearchParams(window.location.search);
          const urlKey = (params.get('qlkey') || '').trim();
          if (urlKey && urlKey.startsWith('qlk_')) {
            localStorage.setItem(STORAGE_QL_KEY, urlKey);
            urlBootstrapped = true;
            params.delete('qlkey');
            const clean = window.location.pathname + (params.toString() ? '?' + params.toString() : '') + window.location.hash;
            try { window.history.replaceState(window.history.state, '', clean); } catch {}
            return urlKey;
          }
        }
        const stored = (localStorage.getItem(STORAGE_QL_KEY) || '').trim();
        return stored || DEFAULT_QURANLAB_KEY;
      } catch {
        return DEFAULT_QURANLAB_KEY;
      }
    }

    function consumeUrlBootstrapFlag() {
      const v = urlBootstrapped;
      urlBootstrapped = false;
      return v;
    }

    function setSavedKey(key) {
      const clean = (key || '').trim();
      try {
        if (clean) localStorage.setItem(STORAGE_QL_KEY, clean);
        else localStorage.removeItem(STORAGE_QL_KEY);
      } catch {}
      if (clean !== activeKey) {
        return close().then(() => clean);
      }
      return Promise.resolve(clean);
    }

    function getEnginePref() {
      try {
        const v = localStorage.getItem(STORAGE_ENGINE_PREF);
        if (v === 'tajweedformer' || v === 'webspeech' || v === 'auto') return v;
      } catch {}
      return 'auto';
    }

    function setEnginePref(pref) {
      try { localStorage.setItem(STORAGE_ENGINE_PREF, pref); } catch {}
    }

    function isSdkLoaded() {
      return typeof globalThis !== 'undefined' && !!globalThis.QuranLab && !!globalThis.QuranLab.TajweedClient;
    }

    function shouldUseTajweedFormer() {
      const pref = getEnginePref();
      if (pref === 'webspeech') return false;
      const key = getSavedKey();
      return !!key && isSdkLoaded();
    }

    function formatArabicError(err) {
      const code = err && err.code ? err.code : '';
      const cause = err && err.errorCause ? err.errorCause : null;
      const map = {
        invalid_key: 'مفتاح TajweedFormer غير صالح أو تم حذفه — تأكد من نسخه بشكل كامل من sdk.quranlab.ai.',
        server_rejected: cause && cause.errorCode === 'origin_not_allowed'
          ? `رابط موقعك (${typeof window !== 'undefined' ? window.location.origin : ''}) غير مُضاف في إعدادات المفتاح على sdk.quranlab.ai.`
          : 'رفض خادم Quran Lab هذا المفتاح — تأكد من إضافة رابط الموقع الصحيح في إعدادات المفتاح.',
        needs_connection: cause && cause.needs === 'lease'
          ? 'يلزم اتصال إنترنت لحظي لتجديد تصريح تشغيل النموذج، ثم يعمل أوفلاين.'
          : 'يلزم اتصال بالإنترنت في أول مرة فقط لتحميل نموذج TajweedFormer (~56 ميجا)، وبعدها يعمل أوفلاين.',
        microphone_denied: 'تم رفض إذن الميكروفون — اسمح به من إعدادات المتصفح.',
        microphone_unavailable: 'لم يُعثر على ميكروفون متاح أو هناك تطبيق آخر يستخدمه.',
        storage_full: 'مساحة التخزين في المتصفح ممتلئة — فرّغ ~70 ميجا لتحميل النموذج.',
        runtime_unsupported: 'هذا المتصفح لا يدعم WebAssembly SIMD — يمكنك استخدام محرك المتصفح أو فتح الموقع في Chrome/Edge/Safari حديث.',
        download_failed: 'توقّف تحميل النموذج بسبب الشبكة — اضغط إعادة المحاولة وسيُكمل من حيث توقف.'
      };
      return map[code] || (err && err.message ? `تنبيه TajweedFormer: ${err.message}` : 'تعذّر تشغيل TajweedFormer V4.');
    }

    async function ensureClient(explicitKey) {
      const key = (explicitKey || getSavedKey() || '').trim();
      if (!key) throw new Error('لم يتم إدخال مفتاح TajweedFormer V4 بعد.');
      if (!isSdkLoaded()) throw new Error('مكتبة TajweedFormer لم تُحمَّل بعد — تأكد من الاتصال بالإنترنت.');

      if (client && activeKey === key) return client;
      if (client) await close();

      client = await globalThis.QuranLab.TajweedClient.create({
        key,
        appVersion: '7.0.0',
        storage: 'muhaffiz_v7'
      });
      activeKey = key;
      return client;
    }

    async function ensureModel(onProgress) {
      if (model) return model;
      if (initPromise) return initPromise;
      initPromise = (async () => {
        try {
          const cl = await ensureClient();
          if (typeof onProgress === 'function') {
            await cl.prefetch({ onProgress });
          }
          model = await cl.model();
          // Fetch full reference pack (~1 MB, cached once) in background/await
          if (model.reference) {
            try {
              if (!model.reference.isDownloaded) await model.reference.fetch();
              refReady = true;
            } catch {
              refReady = false;
            }
          }
          return model;
        } finally {
          initPromise = null;
        }
      })();
      return initPromise;
    }

    async function getAyahReferenceGroups(surahNum, ayahNum) {
      const k = `${surahNum}:${ayahNum}`;
      if (refCache.has(k)) return refCache.get(k);
      if (!model || !model.reference) return null;

      try {
        if (!model.reference.isDownloaded) {
          await model.reference.fetch();
          refReady = true;
        }
        if (typeof model.reference.words === 'function') {
          const rw = await model.reference.words(surahNum, ayahNum);
          const groups = groupReferenceWords(rw);
          if (groups.length) {
            refCache.set(k, groups);
            return groups;
          }
        }
      } catch {
        // Fallback to lighter units() if full pack wasn't fetched
      }
      try {
        if (typeof model.reference.units === 'function') {
          const uRes = await model.reference.units(surahNum, ayahNum);
          const groups = unitsResultToGroups(uRes);
          if (groups.length) {
            refCache.set(k, groups);
            return groups;
          }
        }
      } catch {}
      return null;
    }

    async function prepareWordsWithReference(words) {
      // Group words by (surahNum, ayahNum)
      const byAyah = new Map();
      for (let i = 0; i < words.length; i++) {
        const w = words[i];
        const k = `${w.surahNum}:${w.ayahNum}`;
        if (!byAyah.has(k)) byAyah.set(k, { surahNum: w.surahNum, ayahNum: w.ayahNum, list: [] });
        byAyah.get(k).list.push(w);
      }
      for (const entry of byAyah.values()) {
        const groups = await getAyahReferenceGroups(entry.surahNum, entry.ayahNum);
        bindAyahReferenceToMushafWords(entry.list, groups);
      }
    }

    /**
     * Instant-start reference preparation for long surahs (e.g. full Al-Baqarah, 286 ayahs):
     * 1. Immediately binds fast Uthmani fallback + expanded legal forms synchronously to ALL words.
     * 2. Awaits official Quran Lab reference groups ONLY for the first `initialAyahCount` ayahs
     *    so the microphone opens with zero UI freeze.
     * 3. Smoothly upgrades remaining ayahs in small non-blocking background chunks.
     */
    async function prepareWordsWithReferenceLazy(words, initialAyahCount) {
      const immediateCount = typeof initialAyahCount === 'number' && initialAyahCount > 0 ? initialAyahCount : 4;
      const myEpoch = ++prepEpoch;
      const byAyah = new Map();
      for (let i = 0; i < words.length; i++) {
        const w = words[i];
        const k = `${w.surahNum}:${w.ayahNum}`;
        if (!byAyah.has(k)) byAyah.set(k, { surahNum: w.surahNum, ayahNum: w.ayahNum, list: [] });
        byAyah.get(k).list.push(w);
      }
      const entries = Array.from(byAyah.values());

      // 1) Synchronous fallback + expanded forms for every ayah immediately
      for (let i = 0; i < entries.length; i++) {
        const list = entries[i].list;
        const alreadyBound = list.length > 0 && list[0].refForms && list[0].refForms.length > 0;
        if (!alreadyBound) bindAyahReferenceToMushafWords(list, null);
      }

      // 2) Await official reference groups for the first few ayahs right away
      const headEnd = Math.min(entries.length, immediateCount);
      for (let i = 0; i < headEnd; i++) {
        if (myEpoch !== prepEpoch) return;
        const entry = entries[i];
        const groups = await getAyahReferenceGroups(entry.surahNum, entry.ayahNum);
        if (groups) bindAyahReferenceToMushafWords(entry.list, groups);
      }

      // 3) Hydrate remaining ayahs gently in background without blocking the event loop
      if (headEnd < entries.length) {
        (async () => {
          for (let i = headEnd; i < entries.length; i++) {
            if (myEpoch !== prepEpoch || !model) return;
            const entry = entries[i];
            const groups = await getAyahReferenceGroups(entry.surahNum, entry.ayahNum);
            if (myEpoch !== prepEpoch) return;
            if (groups) bindAyahReferenceToMushafWords(entry.list, groups);
            if ((i - headEnd) % 3 === 2) {
              await new Promise(r => setTimeout(r, 0));
            }
          }
        })().catch(() => {});
      }
    }

    async function close() {
      prepEpoch++;
      try { if (model) await model.close(); } catch {}
      try { if (client) await client.close(); } catch {}
      model = null;
      client = null;
      activeKey = null;
      refReady = false;
      refCache.clear();
    }

    async function getStatus() {
      const key = getSavedKey();
      const pref = getEnginePref();
      let storageBytes = 0;
      let ready = !!model;
      if (client) {
        try {
          const st = await client.storage();
          if (st && Array.isArray(st.models)) {
            storageBytes = st.models.reduce((acc, m) => acc + (m.bytes || 0), 0);
          }
        } catch {}
      }
      return {
        sdkLoaded: isSdkLoaded(),
        hasKey: !!key,
        keyPreview: key ? (key.slice(0, 10) + '...' + key.slice(-4)) : '',
        pref,
        activeEngine: shouldUseTajweedFormer() ? 'tajweedformer' : 'webspeech',
        modelLoaded: ready,
        refReady,
        storageBytes,
        origin: typeof window !== 'undefined' && window.location ? window.location.origin : ''
      };
    }

    return {
      getSavedKey,
      setSavedKey,
      consumeUrlBootstrapFlag,
      getEnginePref,
      setEnginePref,
      isSdkLoaded,
      shouldUseTajweedFormer,
      ensureClient,
      ensureModel,
      getClient: () => client,
      getModel: () => model,
      getAyahReferenceGroups,
      prepareWordsWithReference,
      prepareWordsWithReferenceLazy,
      formatArabicError,
      getStatus,
      close
    };
  }

  // ==========================================================================
  // 7. LIVE AUDIO WAVEFORM, ADAPTIVE SOFT-AGC & MIC VOLUME METER HELPER
  // ==========================================================================

  /**
   * Computes normalized RMS [0..1] and peak from Float32 PCM samples, plus
   * gentle volume health hint ('silent' | 'low' | 'good' | 'loud').
   */
  function analyzePcmLevel(samples) {
    if (!samples || !samples.length) return { rms: 0, peak: 0, health: 'silent' };
    let sumSq = 0;
    let peak = 0;
    for (let i = 0; i < samples.length; i++) {
      const v = Math.abs(samples[i]);
      sumSq += v * v;
      if (v > peak) peak = v;
    }
    const rms = Math.sqrt(sumSq / samples.length);
    let health = 'good';
    if (rms < 0.004) health = 'silent';
    else if (rms < 0.014) health = 'low';
    else if (peak > 0.96) health = 'loud';
    return { rms, peak, health };
  }

  /**
   * Adaptive soft-AGC normalizer for mobile browsers (especially Samsung/Android
   * raw UNPROCESSED mic streams where autoGainControl is disabled by the SDK).
   * - Never amplifies room silence (rawRms < minSpeechRms -> gain relaxes to 1.0x).
   * - Smoothly lifts quiet recitation toward targetRms (~0.095) with soft tanh limiting.
   * - Never attenuates normal/clear mics (minGain = 1.0x) and always returns an owned
   *   Float32Array so downstream session.push() never detaches caller buffers.
   */
  function createAdaptiveMicNormalizer(opts) {
    const targetRms = (opts && opts.targetRms) || 0.095;
    const minSpeechRms = (opts && opts.minSpeechRms) || 0.0015;
    const maxGain = (opts && opts.maxGain) || 7.5;
    const minGain = 1.0;
    let gain = 1.0;

    return {
      process(samples) {
        if (!samples || !samples.length) {
          return { samples: new Float32Array(0), rawRms: 0, outRms: 0, peak: 0, gain, health: 'silent' };
        }
        let sumSq = 0;
        let peak = 0;
        for (let i = 0; i < samples.length; i++) {
          const v = Math.abs(samples[i]);
          sumSq += v * v;
          if (v > peak) peak = v;
        }
        const rawRms = Math.sqrt(sumSq / samples.length);

        if (rawRms < minSpeechRms) {
          // Pure room silence -> gently relax gain toward 1.0 (never boost background hiss)
          gain = gain * 0.96 + 1.0 * 0.04;
        } else {
          const rmsDesired = targetRms / rawRms;
          const peakCap = peak > 0.001 ? (0.88 / peak) : maxGain;
          const desired = Math.max(minGain, Math.min(maxGain, rmsDesired, peakCap));
          // Fast attack on loud transients (prevent clipping), smooth lift on quiet speech
          const alpha = desired < gain ? 0.50 : 0.28;
          gain = gain * (1 - alpha) + desired * alpha;
        }

        const out = new Float32Array(samples.length);
        let outSumSq = 0;
        let outPeak = 0;
        if (gain > 1.03) {
          for (let i = 0; i < samples.length; i++) {
            let s = samples[i] * gain;
            if (s > 0.85 || s < -0.85) s = Math.tanh(s);
            out[i] = s;
            const a = Math.abs(s);
            outSumSq += a * a;
            if (a > outPeak) outPeak = a;
          }
        } else {
          out.set(samples);
          outSumSq = sumSq;
          outPeak = peak;
        }
        const outRms = Math.sqrt(outSumSq / samples.length);

        let health = 'good';
        if (rawRms < minSpeechRms) health = 'silent';
        else if (rawRms < 0.004 && outRms < 0.025) health = 'low';
        else if (peak > 0.97) health = 'loud';

        return { samples: out, rawRms, outRms, peak: outPeak, gain, health };
      },
      reset() { gain = 1.0; },
      getGain() { return gain; }
    };
  }

  function updateWaveformBars(containerEl, rms, isListening) {
    if (!containerEl) return;
    const bars = containerEl.children;
    const n = bars.length;
    if (!n) return;
    const scaled = isListening ? Math.min(1, Math.pow(rms * 8.5, 0.72)) : 0;
    const t = Date.now() * 0.012;
    for (let i = 0; i < n; i++) {
      // Bell-curve weighting centered on middle bars + natural ripple
      const centerDist = Math.abs((i - (n - 1) / 2) / ((n - 1) / 2));
      const shape = 1 - centerDist * 0.58;
      const wave = 0.65 + 0.35 * Math.sin(t + i * 0.75);
      const h = isListening
        ? Math.max(14, Math.min(100, Math.round((0.12 + scaled * 0.88 * shape * wave) * 100)))
        : 14;
      bars[i].style.height = h + '%';
    }
  }

  // Export for both browser (globalThis.MuhaffizTajweed) and Node.js unit tests
  const api = {
    TJ3_TOKENS,
    TJ3_ID,
    INTRO_PHONEME_SEQS,
    tj3ToReadableArabic,
    arabicWordToTj3Fallback,
    expandLegalWordForms,
    consonantSkeleton,
    phonemeSubCost,
    phonemeSequenceScore,
    matchPhonemePrefix,
    matchWordFormsPrefix,
    groupReferenceWords,
    unitsResultToGroups,
    bindAyahReferenceToMushafWords,
    createMushafStreamTracker,
    comparePhoneticRecitation,
    encodeFloat32ChunksToWavBlob,
    analyzePcmLevel,
    createAdaptiveMicNormalizer,
    updateWaveformBars,
    manager: createBrowserManager()
  };

  if (typeof module !== 'undefined' && module.exports) {
    module.exports = api;
  } else {
    root.MuhaffizTajweed = api;
  }
})(typeof globalThis !== 'undefined' ? globalThis : window);
