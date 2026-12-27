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

  function arabicWordToTj3Fallback(word) {
    if (!word) return [];
    // Special high-frequency Muqatta'ah & Allah forms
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
      // Skip Quranic annotation marks, tatweel, sukun, shadda, small high signs
      if (/[\u0610-\u061A\u06D6-\u06ED\u0640\u0651\u0652\u0653\u0654\u0655\u06DF-\u06E8\u08D3-\u08FF]/.test(c)) {
        continue;
      }
      if (c === 'آ') {
        out.push(2, 34);
        continue;
      }
      if (c === 'ٱ' || c === 'ا') {
        // Elongates previous fatha or acts as alif madd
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

      if (c === 'و' && out.length && out[out.length - 1] === 33) {
        // Check if followed by a short vowel -> consonant و, else long uu
        const nxt = chars[i + 1];
        if (!nxt || !/[\u064B-\u0650\u0651]/.test(nxt)) {
          out[out.length - 1] = 36;
          continue;
        }
      }
      if ((c === 'ي' || c === 'ى') && out.length && out[out.length - 1] === 32) {
        const nxt = chars[i + 1];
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

  /** Extract consonant skeleton (ids 2..29) for structural word matching. */
  function consonantSkeleton(ids) {
    const out = [];
    for (let i = 0; i < ids.length; i++) {
      const id = ids[i];
      if (isConsonantId(id)) out.push(id);
      else if (id === NASAL_ID) out.push(26);
    }
    return out;
  }

  // ==========================================================================
  // 2. WEIGHTED PHONEME DISTANCE & CONTINUOUS STREAM ALIGNMENT
  // ==========================================================================

  /**
   * Quran-aware substitution cost between heard token a and expected token b.
   * Lower cost = closer acoustically/phonetically.
   */
  function phonemeSubCost(heardId, expId, tolerant) {
    if (heardId === expId) return 0;
    // Vowel length swap (a <-> aa, i <-> ii, u <-> uu)
    if (isVowelId(heardId) && isVowelId(expId)) {
      if (Math.abs(heardId - expId) === 3) {
        return tolerant ? 0.30 : 0.55; // same vowel quality, different duration
      }
      return tolerant ? 0.50 : 0.85;   // different vowel quality (harakah error)
    }
    // Nasal ikhfa <-> noon/meem
    if ((heardId === NASAL_ID && (expId === 26 || expId === 25)) ||
        (expId === NASAL_ID && (heardId === 26 || heardId === 25))) {
      return 0.25;
    }
    // Confusable consonants
    if (CONFUSABLE_PAIRS.has(heardId + ':' + expId)) {
      return tolerant ? 0.65 : 0.95;
    }
    // Consonant vs vowel mismatch is heavily penalized
    if (isVowelId(heardId) !== isVowelId(expId)) {
      return 1.35;
    }
    return 1.0;
  }

  function phonemeInsDelCost(id, tolerant) {
    if (isShortVowelId(id)) return tolerant ? 0.55 : 0.80;
    if (isLongVowelId(id)) return tolerant ? 0.70 : 0.95;
    if (id === NASAL_ID) return 0.45;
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

    const slack = maxSlackAhead !== undefined ? maxSlackAhead : Math.max(3, Math.ceil(m * 0.45));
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
    const minEnd = Math.max(1, Math.min(n, m - Math.max(1, Math.floor(m * 0.4))));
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
    const score = Math.max(0, 1 - bestCost / denom);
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
          if (bestNext >= 0.78) {
            nextConfirmed = true;
            combinedScore = Math.min(1.0, combinedScore + 0.04);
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
        mushafWords[i].refForms = u.length ? [u] : [];
        mushafWords[i].refMeta = null;
      }
      return;
    }

    const R = refGroups.length;
    if (M === R) {
      for (let i = 0; i < M; i++) {
        mushafWords[i].refUnits = refGroups[i].units;
        mushafWords[i].refForms = refGroups[i].forms;
        mushafWords[i].refMeta = { flags: refGroups[i].flags, madd: refGroups[i].madd };
      }
      return;
    }

    // M !== R: align using consonant skeleton DP allowing 1:1, 2:1 (split ref), 1:2 (merge ref)
    const mFallback = mushafWords.map(w => arabicWordToTj3Fallback(w.display || w.norm));
    const mSkel = mFallback.map(consonantSkeleton);
    const rSkel = refGroups.map(g => consonantSkeleton(g.units));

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
        mushafWords[i - 1].refForms = refGroups[j - 1].forms;
        mushafWords[i - 1].refMeta = { flags: refGroups[j - 1].flags, madd: refGroups[j - 1].madd };
        i--; j--;
      } else if (p === 2) {
        // Split 1 ref group proportionally across 2 Mushaf words using first word's fallback length
        const g = refGroups[j - 1];
        const splitAt = Math.min(Math.max(1, mFallback[i - 2].length), Math.max(1, g.units.length - 1));
        const u1 = g.units.slice(0, splitAt);
        const u2 = g.units.slice(splitAt);
        mushafWords[i - 2].refUnits = u1;
        mushafWords[i - 2].refForms = [u1];
        mushafWords[i - 2].refMeta = null;
        mushafWords[i - 1].refUnits = u2;
        mushafWords[i - 1].refForms = g.forms
          .map(f => f.length > splitAt ? f.slice(splitAt) : u2)
          .filter(f => f.length > 0);
        if (!mushafWords[i - 1].refForms.length) mushafWords[i - 1].refForms = [u2];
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
        mushafWords[i - 1].refForms = mergedForms.length ? mergedForms : [mergedU];
        mushafWords[i - 1].refMeta = { flags: g1.flags.concat(g2.flags), madd: g1.madd.concat(g2.madd) };
        i--; j -= 2;
      } else if (p === 4) {
        const u = mFallback[i - 1];
        mushafWords[i - 1].refUnits = u;
        mushafWords[i - 1].refForms = u.length ? [u] : [];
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

    let streamPos = 0;           // number of non-bar heard phonemes consumed
    let introDone = !allowIntroSkip;
    let lastErrorPos = -1;       // prevents repeated errors on same span
    let silenceSinceMs = null;

    function getThresholds() {
      return tolerant
        ? { reveal: 0.76, settledReveal: 0.72, lookahead: 0.78, repeat: 0.80 }
        : { reveal: 0.84, settledReveal: 0.80, lookahead: 0.84, repeat: 0.84 };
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
     *   - { type: 'intro_skipped', message }
     *   - { type: 'reveal', idx, heardArabic, tajweedTip }
     *   - { type: 'soft_warn', idx, heardArabic }
     *   - { type: 'strict_error', idx, heardArabic, skippedHint }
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

      // Helper: try matching word at offset 0, and if noisy/leftover phonemes sit at front,
      // allow up to 3-phoneme (or next word-bar) leading slip when it produces a strong clean match!
      function matchWithSlip(avail, wordObj, isTol, nextW) {
        const base = matchWordFormsPrefix(avail, wordObj, isTol, nextW);
        if (base.score >= 0.84) return { ...base, slip: 0 };

        let best = { ...base, slip: 0 };
        const maxSlip = Math.min(4, Math.max(0, avail.length - 2));
        for (let slip = 1; slip <= maxSlip; slip++) {
          const isBar = wordStarts.has(streamPos + slip);
          // Slight penalty for skipping leading phonemes unless aligned on a model word boundary
          const penalty = isBar ? 0.01 : 0.03 * slip;
          const cand = matchWordFormsPrefix(avail.slice(slip), wordObj, isTol, nextW);
          const adj = cand.score - penalty;
          if (cand.score >= 0.82 && adj > best.score + 0.04) {
            best = { ...cand, score: adj, rawScore: cand.score, slip, endK: slip + cand.endK };
          }
        }
        return best;
      }

      // Keep UI preview readable with word spaces preserved (last ~28 tokens in Arabic)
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

        // 0) Skip Isti'adha / Basmala at the start of a surah (ayah 1)
        if (!introDone && cursor <= 1 && avail.length >= 10) {
          let introMatched = null;
          for (let s = 0; s < INTRO_PHONEME_SEQS.length; s++) {
            const seq = INTRO_PHONEME_SEQS[s];
            if (avail.length + 3 < seq.length) continue;
            const res = matchPhonemePrefix(avail, seq, true, 5);
            if (res.score >= 0.72 && res.endK >= Math.floor(seq.length * 0.7)) {
              if (!introMatched || res.score > introMatched.score) introMatched = res;
            }
          }
          if (introMatched) {
            streamPos += introMatched.endK;
            actions.push({ type: 'intro_skipped', message: 'تقبّل الله — ابدأ بأول آية الآن...' });
            continue;
          }
        }

        const target = words[cursor];
        const nextWord = cursor + 1 < words.length ? words[cursor + 1] : null;
        const minFormLen = target.refForms && target.refForms.length
          ? Math.min(...target.refForms.map(f => f.length))
          : (target.refUnits ? target.refUnits.length : 2);
        const maxFormLen = target.refForms && target.refForms.length
          ? Math.max(...target.refForms.map(f => f.length))
          : (target.refUnits ? target.refUnits.length : 4);

        // Wait until enough phonemes have arrived to reasonably cover this word
        const minNeeded = Math.max(2, Math.floor(minFormLen * 0.65));
        if (avail.length < minNeeded && !isFinal && !isSilent) {
          break;
        }

        // 1) Primary match against all legal forms of the current expected word (with stray-phoneme slip guard)
        const m = matchWithSlip(avail, target, tolerant, nextWord);
        const instantExact = m.score >= 0.90 && m.endK <= settledAvail + 1;
        const enoughForLiveReveal = (m.endK <= settledAvail) || instantExact || m.nextConfirmed || isFinal || isSilent || (avail.length >= m.endK + 2);
        const effectiveThreshold = (m.endK <= settledAvail || isFinal || isSilent) ? th.settledReveal : th.reveal;

        if (m.score >= effectiveThreshold && m.endK > 0 && enoughForLiveReveal) {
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
          advanceCursorSkipFirstShown();
          if (cursor >= words.length) {
            actions.push({ type: 'done' });
            break;
          }
          continue;
        }

        // If the learner might still be pronouncing this word, wait for more audio!
        const hasExcessPhonemes = settledAvail >= maxFormLen + 2;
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
          lastErrorPos = streamPos;
          target.attempts = (target.attempts || 0) + 1;

          // Consume the mismatched utterance cleanly so the learner's immediate retry aligns from index 0
          const consumeErr = foundAhead > 0
            ? Math.min(avail.length, aheadMatch.endK)
            : (nextBarSpan > 0 ? nextBarSpan : Math.min(avail.length, settledAvail || spanLen));
          streamPos += Math.max(1, consumeErr);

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
      },
      setTolerant(val) { tolerant = !!val; },
      skipPendingStream(decoded) {
        const rawTokens = (decoded && Array.isArray(decoded.tokens)) ? decoded.tokens : [];
        let count = 0;
        for (let i = 0; i < rawTokens.length; i++) {
          const id = typeof rawTokens[i] === 'number' ? rawTokens[i] : rawTokens[i].id;
          if (id !== BLANK_ID && id !== WORD_BAR_ID && id !== FOREIGN_ID) count++;
        }
        streamPos = count;
        lastErrorPos = -1;
      },
      resetStream() {
        streamPos = 0;
        lastErrorPos = -1;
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

      // Match at offset 0 or small slip (1..4) if a stray phoneme/filler precedes the word
      let direct = { ...matchWordFormsPrefix(avail, w, true, nextW), slip: 0 };
      if (direct.score < 0.82) {
        const maxSlip = Math.min(4, Math.max(0, avail.length - 2));
        for (let slip = 1; slip <= maxSlip; slip++) {
          const cand = matchWordFormsPrefix(avail.slice(slip), w, true, nextW);
          if (cand.score >= 0.84 && cand.score - 0.02 * slip > direct.score + 0.05) {
            direct = { ...cand, slip, endK: slip + cand.endK };
          }
        }
      }

      if (direct.score >= 0.80 && direct.endK > 0) {
        matched++;
        tokens.push({
          word: w.display,
          clean: w.norm,
          heard: tj3ToReadableArabic(avail.slice(direct.slip || 0, direct.endK)),
          status: 'match'
        });
        pos += direct.endK;
      } else if (direct.score >= 0.62 && direct.endK > 0) {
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
            try { window.history.replaceState({}, '', clean); } catch {}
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

    async function close() {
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
      formatArabicError,
      getStatus,
      close
    };
  }

  // ==========================================================================
  // 7. LIVE AUDIO WAVEFORM & MIC VOLUME METER HELPER
  // ==========================================================================

  /**
   * Computes normalized RMS [0..1] and 16-bar visual heights from Float32 PCM
   * samples, plus gentle volume health hint ('silent' | 'low' | 'good' | 'loud').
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
    updateWaveformBars,
    manager: createBrowserManager()
  };

  if (typeof module !== 'undefined' && module.exports) {
    module.exports = api;
  } else {
    root.MuhaffizTajweed = api;
  }
})(typeof globalThis !== 'undefined' ? globalThis : window);
