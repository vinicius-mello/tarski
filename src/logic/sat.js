// Resolvedor SAT CDCL (aprendizado de cláusulas guiado por conflitos), no estilo MiniSat:
// dois literais vigiados, aprendizado pelo primeiro ponto de implicação única (1UIP),
// heurística de atividade (VSIDS), salvamento de fase e reinícios de Luby.
//
// Interface em literais DIMACS: variáveis 1..n, literal v ou -v.
//   const s = new Solver(); const a = s.newVar(); s.addClause([a, -b]); s.solve();
//   s.value(a) → true/false;  s.stats
//
// Internamente o literal de v (0-based) é 2v (positivo) ou 2v+1 (negativo).

export class Solver {
  constructor() {
    this.nVars = 0;
    this.val = [];        // por variável: 1, -1 ou 0 (livre)
    this.level = [];
    this.reason = [];
    this.activity = [];
    this.phase = [];
    this.watches = [];    // por literal: cláusulas que vigiam esse literal
    this.trail = [];
    this.trailLim = [];
    this.qhead = 0;
    this.varInc = 1;
    this.ok = true;
    this.clauses = [];
    this.learnts = [];
    this.model = null;
    this.stats = { decisions: 0, conflicts: 0, propagations: 0, learnts: 0 };
    this.heap = [];       // variáveis ordenadas por atividade (heap binário de máximo)
    this.heapIdx = [];    // posição de cada variável no heap, ou -1
  }

  // ---------- heap de atividade ----------
  heapUp(i) {
    const h = this.heap, act = this.activity, v = h[i];
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (act[h[p]] >= act[v]) break;
      h[i] = h[p]; this.heapIdx[h[i]] = i; i = p;
    }
    h[i] = v; this.heapIdx[v] = i;
  }

  heapDown(i) {
    const h = this.heap, act = this.activity, v = h[i], n = h.length;
    for (;;) {
      let c = 2 * i + 1;
      if (c >= n) break;
      if (c + 1 < n && act[h[c + 1]] > act[h[c]]) c++;
      if (act[h[c]] <= act[v]) break;
      h[i] = h[c]; this.heapIdx[h[i]] = i; i = c;
    }
    h[i] = v; this.heapIdx[v] = i;
  }

  heapInsert(v) {
    if (this.heapIdx[v] >= 0) return;
    this.heap.push(v);
    this.heapIdx[v] = this.heap.length - 1;
    this.heapUp(this.heap.length - 1);
  }

  heapPop() {
    const h = this.heap, top = h[0], last = h.pop();
    this.heapIdx[top] = -1;
    if (h.length > 0) { h[0] = last; this.heapIdx[last] = 0; this.heapDown(0); }
    return top;
  }

  newVar() {
    this.val.push(0); this.level.push(0); this.reason.push(null);
    this.activity.push(0); this.phase.push(false);
    this.watches.push([], []);
    this.heapIdx.push(-1);
    this.heapInsert(this.nVars);
    return ++this.nVars;
  }

  // ---------- literais ----------
  static toLit(d) { return d > 0 ? 2 * (d - 1) : 2 * (-d - 1) + 1; }
  litValue(l) {
    const v = this.val[l >> 1];
    return (l & 1) ? -v : v;
  }
  decisionLevel() { return this.trailLim.length; }

  enqueue(l, reason) {
    const v = l >> 1;
    this.val[v] = (l & 1) ? -1 : 1;
    this.level[v] = this.decisionLevel();
    this.reason[v] = reason;
    this.trail.push(l);
  }

  // Cláusula nova (só no nível 0). Devolve false se a fórmula ficou insatisfatível.
  addClause(dimacs) {
    if (!this.ok) return false;
    this.cancelUntil(0);
    const seen = new Map();
    const c = [];
    for (const d of dimacs) {
      if (d === 0 || Math.abs(d) > this.nVars) throw new Error(`literal inválido ${d}`);
      const l = Solver.toLit(d);
      const v = this.litValue(l);
      if (v === 1 || seen.get(l ^ 1)) return true; // satisfeita ou tautológica
      if (v === -1 || seen.get(l)) continue;
      seen.set(l, true);
      c.push(l);
    }
    if (c.length === 0) { this.ok = false; return false; }
    if (c.length === 1) {
      this.enqueue(c[0], null);
      if (this.propagate() !== null) this.ok = false;
      return this.ok;
    }
    this.clauses.push(c);
    this.watches[c[0]].push(c);
    this.watches[c[1]].push(c);
    return true;
  }

  // Propagação unitária. Devolve a cláusula em conflito ou null.
  propagate() {
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++];
      const falseLit = p ^ 1;
      const ws = this.watches[falseLit];
      this.stats.propagations++;
      let i = 0, j = 0;
      while (i < ws.length) {
        const c = ws[i++];
        if (c[0] === falseLit) { c[0] = c[1]; c[1] = falseLit; }
        if (this.litValue(c[0]) === 1) { ws[j++] = c; continue; }
        let moved = false;
        for (let k = 2; k < c.length; k++) {
          if (this.litValue(c[k]) !== -1) {
            c[1] = c[k]; c[k] = falseLit;
            this.watches[c[1]].push(c);
            moved = true;
            break;
          }
        }
        if (moved) continue;
        ws[j++] = c;
        if (this.litValue(c[0]) === -1) {
          while (i < ws.length) ws[j++] = ws[i++];
          ws.length = j;
          this.qhead = this.trail.length;
          return c;
        }
        this.enqueue(c[0], c);
      }
      ws.length = j;
    }
    return null;
  }

  bump(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let k = 0; k < this.nVars; k++) this.activity[k] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (this.heapIdx[v] >= 0) this.heapUp(this.heapIdx[v]);
  }

  // Análise de conflito 1UIP: devolve [cláusula aprendida, nível de retorno].
  analyze(confl) {
    const seen = new Uint8Array(this.nVars);
    const learnt = [-1];
    let pathC = 0, p = -1, idx = this.trail.length - 1;
    const dl = this.decisionLevel();
    do {
      for (let k = (p === -1 ? 0 : 1); k < confl.length; k++) {
        const q = confl[k];
        const v = q >> 1;
        if (!seen[v] && this.level[v] > 0) {
          this.bump(v);
          seen[v] = 1;
          if (this.level[v] >= dl) pathC++;
          else learnt.push(q);
        }
      }
      while (!seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx];
      confl = this.reason[p >> 1];
      seen[p >> 1] = 0;
      pathC--;
      idx--;
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    // minimização: tira literais implicados pelos demais (por suas razões)
    for (let k = 1; k < learnt.length; k++) seen[learnt[k] >> 1] = 1;
    const redundant = (lit) => {
      const r = this.reason[lit >> 1];
      if (r === null) return false;
      for (let k = 1; k < r.length; k++) {
        const v = r[k] >> 1;
        if (!seen[v] && this.level[v] > 0) return false;
      }
      return true;
    };
    let j = 1;
    for (let k = 1; k < learnt.length; k++) if (!redundant(learnt[k])) learnt[j++] = learnt[k];
    learnt.length = j;
    let back = 0;
    if (learnt.length > 1) {
      let maxI = 1;
      for (let k = 2; k < learnt.length; k++) {
        if (this.level[learnt[k] >> 1] > this.level[learnt[maxI] >> 1]) maxI = k;
      }
      [learnt[1], learnt[maxI]] = [learnt[maxI], learnt[1]];
      back = this.level[learnt[1] >> 1];
    }
    return [learnt, back];
  }

  cancelUntil(lvl) {
    if (this.decisionLevel() <= lvl) return;
    const lim = this.trailLim[lvl];
    for (let k = this.trail.length - 1; k >= lim; k--) {
      const v = this.trail[k] >> 1;
      this.phase[v] = this.val[v] === 1;
      this.val[v] = 0;
      this.reason[v] = null;
      this.heapInsert(v);
    }
    this.trail.length = lim;
    this.trailLim.length = lvl;
    this.qhead = lim;
  }

  pickBranch() {
    while (this.heap.length > 0) {
      const v = this.heapPop();
      if (this.val[v] === 0) return 2 * v + (this.phase[v] ? 0 : 1);
    }
    return -1;
  }

  // Resolve. Devolve true (satisfatível), false (insatisfatível) ou null (limite atingido).
  solve({ maxConflicts = Infinity } = {}) {
    this.model = null;
    if (!this.ok) return false;
    this.cancelUntil(0);
    if (this.propagate() !== null) { this.ok = false; return false; }
    let restart = 0;
    let budget = 0;
    for (;;) {
      const limit = 100 * luby(restart++);
      const r = this.search(limit);
      budget += limit;
      if (r !== null) return r;
      if (this.stats.conflicts >= maxConflicts) { this.cancelUntil(0); return null; }
      this.cancelUntil(0);
    }
  }

  search(conflictLimit) {
    let conflicts = 0;
    for (;;) {
      const confl = this.propagate();
      if (confl !== null) {
        this.stats.conflicts++;
        conflicts++;
        if (this.decisionLevel() === 0) { this.ok = false; return false; }
        const [learnt, back] = this.analyze(confl);
        this.cancelUntil(back);
        if (learnt.length === 1) {
          this.enqueue(learnt[0], null);
        } else {
          this.learnts.push(learnt);
          this.stats.learnts++;
          this.watches[learnt[0]].push(learnt);
          this.watches[learnt[1]].push(learnt);
          this.enqueue(learnt[0], learnt);
        }
        this.varInc *= 1 / 0.95;
        continue;
      }
      if (conflicts >= conflictLimit) return null;
      const l = this.pickBranch();
      if (l < 0) {
        this.model = this.val.map((x) => x === 1);
        return true;
      }
      this.stats.decisions++;
      this.trailLim.push(this.trail.length);
      this.enqueue(l, null);
    }
  }

  // Valor de uma variável DIMACS no último modelo.
  value(d) {
    if (!this.model) throw new Error('não há modelo');
    return this.model[d - 1];
  }
}

function luby(i) {
  // sequência de Luby: 1 1 2 1 1 2 4 1 1 2 1 1 2 4 8 …
  let size = 1, seq = 0;
  while (size < i + 1) { seq++; size = 2 * size + 1; }
  let x = i;
  while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
  return 2 ** seq;
}
