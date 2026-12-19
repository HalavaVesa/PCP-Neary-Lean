import NearyPCP4.BoundaryInvariant

/-! Necessary parity accounting for physical reads. No global alignment is
claimed here; connecting these facts to all reachable rows remains separate. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.Table1
open NearyPCP4

def bCount : List Sym → Nat
  | [] => 0
  | .b :: xs => bCount xs + 1
  | .c :: xs => bCount xs

/-- The actual reads, not an externally supplied schedule. -/
inductive ReadRun (β : Nat) (u : List Sym) : List Sym → List Sym → List Sym → Prop
  | nil (w) : ReadRun β u [] w w
  | cons {a reads w v z} : w.head? = some a →
      fifoStep β (binaryProduction u) w v → ReadRun β u reads v z →
      ReadRun β u (a :: reads) w z

theorem fifoRun_has_reads (β : Nat) (u : List Sym) {n : Nat} {w v : List Sym}
    (run : fifoRun β (binaryProduction u) n w v) :
    ∃ reads, reads.length = n ∧ ReadRun β u reads w v := by
  induction run with
  | zero w => exact ⟨[], rfl, ReadRun.nil w⟩
  | @cons n w mid v step tail ih =>
    obtain ⟨a, rest, eq, len, next⟩ := step
    obtain ⟨reads, length, rr⟩ := ih
    exact ⟨a :: reads, by simp [length],
      ReadRun.cons (by rw [eq]; rfl) ⟨a, rest, eq, len, next⟩ rr⟩

/-- For even deletion and even c-production, each b-read toggles the queue
length parity and each c-read leaves it unchanged. -/
theorem readRun_length_parity (β : Nat) (u : List Sym) {reads w v : List Sym}
    (hβ : β % 2 = 0) (hu : u.length % 2 = 0)
    (run : ReadRun β u reads w v) :
    v.length % 2 = (w.length + bCount reads) % 2 := by
  induction run with
  | nil => simp [bCount]
  | @cons a reads w mid v head step tail ih =>
    obtain ⟨a', rest, eq, len, next⟩ := step
    have ae : a' = a := by rw [eq] at head; simpa using head
    subst a'
    rw [next, List.length_append, List.length_drop] at ih
    have sub : (w.length - β) % 2 = w.length % 2 := by omega
    cases a <;> simp only [binaryProduction, List.length_cons, List.length_nil, bCount] at ih ⊢
    · omega
    · omega

/-- A c-read is aligned exactly when the number of earlier b-reads has the
appropriate parity. This is a necessary-and-sufficient accounting identity,
not a proof that the actual read prefix has even b-count. -/
theorem table_read_parity_accounting (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) {reads w : List Sym}
    (run : ReadRun (20*p) (word p s h seed app) reads
      ((word p s h seed app).drop (20*p)) w) :
    w.length % 2 = bCount reads % 2 := by
  have he : (20*p)%2 = 0 := by simp [Nat.mul_mod]
  have hu : (word p s h seed app).length % 2 = 0 := by
    rw [word_length, Nat.mul_mod]; simp [Nat.mul_mod]
  have init : ((word p s h seed app).drop (20*p)).length % 2 = 0 := by
    rw [List.length_drop]; omega
  have h := readRun_length_parity (20*p) _ he hu run
  rw [Nat.add_mod, init] at h
  simpa using h


/-- Words built from c and paired b symbols. -/
inductive EvenRuns : List Sym → Prop
  | nil : EvenRuns []
  | c {xs} : EvenRuns xs → EvenRuns (.c :: xs)
  | bb {xs} : EvenRuns xs → EvenRuns (.b :: .b :: xs)

theorem evenRuns_append {xs ys : List Sym} (hx : EvenRuns xs) (hy : EvenRuns ys) :
    EvenRuns (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | c h ih => exact EvenRuns.c ih
  | bb h ih => exact EvenRuns.bb ih

theorem evenRuns_bs (n : Nat) : EvenRuns (List.replicate (2*n) Sym.b) := by
  induction n with
  | zero => exact EvenRuns.nil
  | succ n ih =>
    have eq : 2*(n+1) = (2*n+1)+1 := by omega
    rw [eq, List.replicate_succ, List.replicate_succ]
    exact EvenRuns.bb ih

theorem evenRuns_cs (n : Nat) : EvenRuns (List.replicate n Sym.c) := by
  induction n with
  | zero => exact EvenRuns.nil
  | succ n ih => simpa [List.replicate_succ] using EvenRuns.c ih

theorem evenRuns_total {xs : List Sym} (hx : EvenRuns xs) : bCount xs % 2 = 0 := by
  induction hx with
  | nil => rfl
  | c h ih => exact ih
  | bb h ih => simp only [bCount]; omega

/-- Before every c, an even-run word contains an even number of b symbols. -/
theorem evenRuns_before_c {xs : List Sym} (hx : EvenRuns xs) :
    ∀ i, xs[i]? = some .c → bCount (xs.take i) % 2 = 0 := by
  induction hx with
  | nil => intro i hi; simp at hi
  | @c xs h ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simpa [List.take_succ_cons, bCount] using ih i hi
  | @bb xs h ih =>
    intro i hi
    cases i with
    | zero => simp at hi
    | succ i =>
      cases i with
      | zero => simp at hi
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        have h := ih i hi
        simp only [List.take_succ_cons, bCount]
        omega

theorem short_evenRuns (v : Bool) : EvenRuns (short v) := by
  cases v <;> simp only [short, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  · exact evenRuns_append (evenRuns_bs 6)
      (EvenRuns.c (evenRuns_bs 4))
  · exact evenRuns_append (evenRuns_bs 8)
      (EvenRuns.c (evenRuns_bs 2))

theorem shortWord_evenRuns (w : List Bool) : EvenRuns (shortWord w) := by
  induction w with
  | nil => exact EvenRuns.nil
  | cons a xs ih =>
    exact evenRuns_append (short_evenRuns a) ih

theorem epsilonShort_evenRuns : EvenRuns epsilonShort := by
  simp only [epsilonShort, List.append_assoc]
  exact evenRuns_append (evenRuns_bs 4) (EvenRuns.c (evenRuns_bs 6))

theorem paddingWord_evenRuns (p : Nat) : EvenRuns (paddingWord p) := by
  induction p with
  | zero => exact EvenRuns.nil
  | succ p ih =>
    simpa [paddingWord, List.replicate_succ] using
      evenRuns_append epsilonShort_evenRuns ih


theorem bCount_append (xs ys : List Sym) : bCount (xs ++ ys) = bCount xs + bCount ys := by
  induction xs with
  | nil => simp [bCount]
  | cons a xs ih => cases a <;> simp [bCount, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Removing a final symbol cannot affect a prefix ending at a c. -/
theorem evenRuns_dropLast_before_c {xs : List Sym} (hx : EvenRuns xs) :
    ∀ i, xs.dropLast[i]? = some .c → bCount (xs.dropLast.take i) % 2 = 0 := by
  intro i hi
  have bound : i < xs.length - 1 := by
    have bound' := (List.getElem?_eq_some_iff.mp hi).choose
    simp only [List.length_dropLast] at bound'
    exact bound'
  have hc : xs[i]? = some .c := by
    rw [List.getElem?_dropLast] at hi
    simpa [bound] using hi
  have takeeq : xs.dropLast.take i = xs.take i := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_take, List.getElem?_dropLast]
    by_cases hj : j < i
    · have hj' : j < xs.length - 1 := by omega
      simp [hj, hj']
    · simp [hj]
  rw [takeeq]
  exact evenRuns_before_c hx i hc

/-- Before each c of the truncated startup row, there are evenly many b's. -/
theorem startup_row_before_c (p s : Nat) (seed : List Bool) (hseed : seed ≠ []) :
    ∀ i, ((inputRow (20*p) s seed).drop 1)[i]? = some .c →
      bCount (((inputRow (20*p) s seed).drop 1).take i) % 2 = 0 := by
  have hprefix : EvenRuns (List.replicate (20*p-4) Sym.b ++
      List.replicate (s+4-(21*seed.length+20*p)) Sym.c ++ shortWord seed) := by
    rw [List.append_assoc]
    apply evenRuns_append
    · have eq : 20*p-4 = 2*(10*p-2) := by omega
      rw [eq]; exact evenRuns_bs _
    · exact evenRuns_append (evenRuns_cs _) (shortWord_evenRuns seed)
  have heq : (inputRow (20*p) s seed).drop 1 =
      (List.replicate (20*p-4) Sym.b ++
      List.replicate (s+4-(21*seed.length+20*p)) Sym.c ++ shortWord seed).dropLast := by
    simp only [inputRow, List.cons_append, List.nil_append, List.drop_one, List.tail_cons]
    rw [List.append_assoc, List.dropLast_append_of_ne_nil (shortWord_nonempty seed hseed), List.append_assoc]
  rw [heq]
  exact evenRuns_dropLast_before_c hprefix



/-- The startup row's final omitted b is restored by the following physical
b-read. The combined read sequence again has paired b-runs. -/
theorem startup_row_restored (p s : Nat) (seed : List Bool) (hseed : seed ≠ []) :
    EvenRuns (((inputRow (20*p) s seed).drop 1) ++ [.b]) := by
  obtain ⟨xs, hx⟩ := shortWord_ends_b seed hseed
  have restore : (shortWord seed).dropLast ++ [Sym.b] = shortWord seed := by
    rw [hx]; simp
  change EvenRuns ((List.replicate (20*p-4) Sym.b ++
    List.replicate (s+4-(21*seed.length+20*p)) Sym.c ++
    (shortWord seed).dropLast) ++ [.b])
  rw [List.append_assoc, List.append_assoc, restore]
  apply evenRuns_append
  · have eq : 20*p-4 = 2*(10*p-2) := by omega
    rw [eq]; exact evenRuns_bs _
  · exact evenRuns_append (evenRuns_cs _) (shortWord_evenRuns seed)

/-- Actual reads are the given old-input grid until that input is exhausted. -/
theorem readRun_old_samples (β : Nat) (u : List Sym) {reads w v : List Sym}
    (run : ReadRun β u reads w v) (hβ : 0 < β)
    (cover : reads.length * β ≤ w.length) :
    ∀ i, i < reads.length → reads[i]? = w[i*β]? := by
  induction run with
  | nil => simp
  | @cons a reads w mid v head step tail ih =>
    intro i hi
    obtain ⟨a', rest, eq, len, next⟩ := step
    have ae : a' = a := by rw [eq] at head; simpa using head
    subst a'
    cases i with
    | zero => simpa [eq] using head.symm.symm
    | succ i =>
      have nle : reads.length*β ≤ (w.drop β).length := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at cover
        simp only [List.length_drop]
        omega
      have ncover : reads.length*β ≤ mid.length := by
        rw [next, List.length_append]
        omega
      have eqi := ih ncover i (by simp at hi; omega)
      simp only [List.getElem?_cons_succ]
      rw [eqi, next, List.getElem?_append_left]
      · rw [List.getElem?_drop]
        congr 1
        simp [Nat.add_mul, Nat.add_comm]
      · simp only [List.length_drop]
        simp only [List.length_drop] at nle
        have hi' : i < reads.length := by simpa using hi
        have hm := Nat.mul_le_mul_right β (show i+1 ≤ reads.length by omega)
        have hm' : i*β + β ≤ reads.length*β := by
          simpa [Nat.add_mul] using hm
        omega



/-- Extensional uniqueness of the actual reads over a deterministic run. -/
theorem readRun_unique (β : Nat) (u : List Sym) {xs ys w v z : List Sym}
    (a : ReadRun β u xs w v) (b : ReadRun β u ys w z)
    (hlen : xs.length = ys.length) : xs = ys := by
  induction a generalizing ys z with
  | nil => cases ys <;> simp_all
  | @cons x xs w mid v hx sx tx ih =>
    cases b with
    | nil => simp at hlen
    | @cons y ys w mid' z hy sy ty =>
      have eqhead : x = y := by rw [hx] at hy; exact Option.some.inj hy
      subst y
      have em : mid = mid' := fifoStep_deterministic β (binaryProduction u) sx sy
      subst mid'
      have eqtail := ih ty (by simpa using hlen)
      simp [eqtail]


theorem readRun_to_fifo (β : Nat) (u : List Sym) {reads w v : List Sym}
    (run : ReadRun β u reads w v) : fifoRun β (binaryProduction u) reads.length w v := by
  induction run with
  | nil => exact fifoRun.zero _
  | cons head step tail ih => exact fifoRun.cons step ih

theorem readRun_split (β : Nat) (u : List Sym) {reads w v : List Sym}
    (run : ReadRun β u reads w v) (i : Nat) (hi : i < reads.length) :
    ∃ pre a post mid, reads = pre ++ a :: post ∧ pre.length = i ∧
      ReadRun β u pre w mid ∧ mid.head? = some a := by
  induction run generalizing i with
  | nil => simp at hi
  | @cons x xs w mid v head step tail ih =>
    cases i with
    | zero => exact ⟨[], x, xs, w, rfl, rfl, ReadRun.nil _, head⟩
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      obtain ⟨pre, a, post, state, eq, plen, r, ha⟩ := ih i hi'
      exact ⟨x :: pre, a, post, state, by simp [eq], by simp [plen],
        ReadRun.cons head step r, ha⟩

/-- If the old object covers all reads except possibly the last crossing,
the actual reads are precisely its grid row, also for arbitrary waiting
suffixes. -/
theorem readRun_row (β : Nat) (u obj old row v : List Sym)
    (hβ : 0 < β) (rowlen : row.length > 0)
    (lower : (row.length-1)*β < obj.length)
    (samples : ∀ i, i < row.length → obj[i*β]? = row[i]?)
    (run : fifoRun β (binaryProduction u) row.length (obj ++ old) v) :
    ReadRun β u row (obj ++ old) v := by
  obtain ⟨reads, rlen, rr⟩ := fifoRun_has_reads β u run
  have get : ∀ i, i < row.length → reads[i]? = row[i]? := by
    intro i hi
    have oldgrid : i*β < obj.length := by
      have hm := Nat.mul_le_mul_right β (show i ≤ row.length-1 by omega)
      omega
    obtain ⟨pre, a, post, mid, eq, plen, rp, ha⟩ :=
      readRun_split β u rr i (by omega)
    have prefixrun := readRun_to_fifo β u rp
    obtain ⟨out, hmid⟩ := fifo_run_suffix β u prefixrun
    have statehead : mid[0]? = some a := by cases mid <;> simpa using ha
    have oldhead : mid[0]? = obj[i*β]? := by
      rw [hmid, plen, List.getElem?_append_left]
      · rw [List.getElem?_drop]
        simpa using List.getElem?_append_left (l₂ := old) oldgrid
      · simp only [List.length_drop, List.length_append]; omega
    have reada : reads[i]? = some a := by
      rw [eq, ← plen, List.getElem?_append_right (by omega)]
      simp
    rw [reada, ← statehead, oldhead, samples i hi]
  have eq : reads = row := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < row.length
    · exact get i hi
    · have hn : reads.length ≤ i := by omega
      simp [List.getElem?_eq_none hn, List.getElem?_eq_none (show row.length ≤ i by omega)]
  simpa [eq] using rr


/-- An even-run read schedule yields even queue length at every internal
c-read, even when the last read crosses the old object boundary. -/
theorem readRun_even_segment (β : Nat) (u row w v : List Sym)
    (hβ : β % 2 = 0) (hu : u.length % 2 = 0) (hw : w.length % 2 = 0)
    (roweven : EvenRuns row) (run : ReadRun β u row w v) :
    v.length % 2 = 0 ∧
    ∀ i state, i < row.length →
      fifoRun β (binaryProduction u) i w state → state.head? = some .c →
      state.length % 2 = 0 := by
  constructor
  · have parity := readRun_length_parity β u hβ hu run
    have cnt := evenRuns_total roweven
    omega
  · intro i state hi stateRun hc
    obtain ⟨pre, a, post, mid, eq, plen, rp, head⟩ := readRun_split β u run i hi
    have pref := readRun_to_fifo β u rp
    rw [plen] at pref
    have same : state = mid := by
      have z := fifoRun_prefix β (binaryProduction u) stateRun pref (by omega)
      have z' : fifoRun β (binaryProduction u) 0 state mid := by simpa using z
      cases z'; rfl
    subst state
    rw [hc] at head
    have aa : a = Sym.c := by simpa using head.symm
    subst a
    have rowc : row[i]? = some .c := by
      rw [eq, ← plen, List.getElem?_append_right (by omega)]
      simp
    have preeq : pre = row.take i := by
      rw [eq, ← plen, List.take_append]
      simp
    have cnt := evenRuns_before_c roweven i rowc
    have par := readRun_length_parity β u hβ hu rp
    rw [preeq] at par
    omega


theorem readRun_append (β : Nat) (u : List Sym) {xs ys w mid v : List Sym}
    (left : ReadRun β u xs w mid) (right : ReadRun β u ys mid v) :
    ReadRun β u (xs ++ ys) w v := by
  induction left with
  | nil => exact right
  | cons head step tail ih => exact ReadRun.cons head step (ih right)

/-- Startup including the b following the truncated input row has an even
queue at its exact endpoint, and all its internal c-reads are even. -/
theorem startup_completion_parity (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 20*p+1 ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4) :
    ∃ v, fifoRun (20*p) (binaryProduction (word p s h seed app)) s
      ((word p s h seed app).drop (20*p)) v ∧ v.length % 2 = 0 ∧
      ∀ i state, i < s →
        fifoRun (20*p) (binaryProduction (word p s h seed app)) i
          ((word p s h seed app).drop (20*p)) state →
        state.head? = some .c → state.length % 2 = 0 := by
  let u := word p s h seed app
  let row := (inputRow (20*p) s seed).drop 1
  let t := s+4-(21*seed.length+20*p)
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hu : 4 ≤ u.length := by
    rw [show u = word p s h seed app from rfl, word_length]
    have hmul := Nat.mul_le_mul_right (20*p) (show 1 ≤ s by omega)
    simp only [Nat.one_mul] at hmul
    omega
  have rowlen : row.length = s-1 := by
    have hrow := inputRow_length (20*p) s seed (by omega) hseed (by omega)
    simp [row, hrow]
  have hr := startup_exact p s h seed app hp hs hseed (by omega)
  change fifoRun (20*p) (binaryProduction u) (s-1) (u.drop (20*p))
    (List.replicate (20*p-4) .b ++ (List.replicate t u).flatten ++
      (seed.flatMap (fun v => nearyBlock u (if v then 16 else 12))).dropLast) at hr
  rw [hn, List.replicate_succ, List.flatten_cons] at hr
  let tail := (List.replicate n u).flatten ++
      (seed.flatMap (fun v => nearyBlock u (if v then 16 else 12))).dropLast
  let mid := List.replicate (20*p-4) Sym.b ++ u ++ tail
  have hr' : fifoRun (20*p) (binaryProduction u) row.length (u.drop (20*p)) mid := by
    simpa [rowlen, mid, tail, List.append_assoc] using hr
  have lower : (row.length-1)*(20*p) < (u.drop (20*p)).length := by
    rw [rowlen, List.length_drop, show u = word p s h seed app from rfl, word_length]
    have hm := Nat.mul_le_mul_right (20*p) (show (s-1-1)+2 ≤ s by omega)
    simp only [Nat.add_mul] at hm
    omega
  have samples : ∀ i, i < row.length → (u.drop (20*p))[i*(20*p)]? = row[i]? := by
    intro i hi
    exact input_samples p s h seed app hp (by omega)
      (inputRow_length _ _ _ (by omega) hseed (by omega)) i (by omega)
  have rr := readRun_row (20*p) u (u.drop (20*p)) [] row mid (by omega)
    (by omega) lower samples (by simpa using hr')
  have step : fifoStep (20*p) (binaryProduction u) mid (u.drop 4 ++ tail ++ [.b]) := by
    simpa [mid] using initial_completion_b (20*p) u tail (by omega) hu
  have head : mid.head? = some Sym.b := by
    have hrep : 0 < 20*p-4 := by omega
    cases he : 20*p-4 with
    | zero => omega
    | succ k => simp [mid, he, List.replicate_succ]
  have one : ReadRun (20*p) u [.b] mid (u.drop 4 ++ tail ++ [.b]) :=
    ReadRun.cons head step (ReadRun.nil _)
  have rr' : ReadRun (20*p) u row (u.drop (20*p)) mid := by simpa using rr
  have all := readRun_append (20*p) u rr' one
  have hinit : (u.drop (20*p)).length % 2 = 0 := by
    simp only [List.length_drop]
    have he : u.length % 2 = 0 := by simp [u, word_length, Nat.mul_mod]
    have hb : (20*p)%2 = 0 := by simp [Nat.mul_mod]
    omega
  have heven := readRun_even_segment (20*p) u (row ++ [.b]) (u.drop (20*p)) _
    (by simp [Nat.mul_mod]) (by simp [u, word_length, Nat.mul_mod]) hinit
    (startup_row_restored p s seed hseed) all
  refine ⟨_, ?_, heven.1, ?_⟩
  · have run := readRun_to_fifo (20*p) u all
    simpa [rowlen, Nat.sub_add_cancel (show 1 ≤ s by omega)] using run
  · intro i state hi r hc
    apply heven.2 i state (by simp [rowlen]; omega) r hc


/-- Physical block traversal carries its actual sampled row, including the
crossing read, and transfers even parity to its endpoint and all prefixes. -/
theorem physical_block_parity (p s h m a : Nat) (seed : List Bool) (app : Nat → List Bool)
    (row old out : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 20*p+1 ≤ s) (ha : a ≤ 20)
    (hrow : row.length = s + (if m = 0 then 1 else 0))
    (hread : ∀ k, k < s + (if m = 0 then 1 else 0) →
      ((nearyBlock (word p s h seed app) a).drop (phase p m))[k*(20*p)]? = row[k]?)
    (hout : emit (word p s h seed app) row = out)
    (heven : EvenRuns row)
    (hstart : (((nearyBlock (word p s h seed app) a).drop (phase p m)) ++ old).length % 2 = 0) :
    let start := ((nearyBlock (word p s h seed app) a).drop (phase p m)) ++ old
    let finish := (old ++ out).drop (phase p ((m+1)%p))
    finish.length % 2 = 0 ∧ ∀ i state, i < row.length →
      fifoRun (20*p) (binaryProduction (word p s h seed app)) i start state →
      state.head? = some .c → state.length % 2 = 0 := by
  dsimp
  let u := word p s h seed app
  let obj := (nearyBlock u a).drop (phase p m)
  have hg := neary_block_geometry p m s a u hp hm (by omega) ha (word_length p s h seed app)
  have lower : (row.length-1)*(20*p) < obj.length := by
    rw [hrow]
    exact hg.1
  have run := physical_block_suffix p s h m a seed app row old out hp hm hs ha hrow hread hout
  have run' : fifoRun (20*p) (binaryProduction u) row.length (obj ++ old)
      ((old ++ out).drop (phase p ((m+1)%p))) := by simpa [u, obj, hrow] using run
  have rr := readRun_row (20*p) u obj old row _ (by omega) (by rw [hrow]; split <;> omega)
    lower (by simpa [obj, u, hrow] using hread) run'
  exact readRun_even_segment (20*p) u row (obj ++ old) _ (by simp [Nat.mul_mod])
    (by simp [u, word_length, Nat.mul_mod]) hstart heven rr



/-- The repaired bb exceptional row has the same even-read property. -/
theorem exceptional_block_parity (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (old : List Sym)
    (hp : 0 < p) (hh : 0 < h) (hhp : h < p) (hs : 21*p ≤ s)
    (hbound : 21*(app h).length ≤ s)
    (hstart : ((nearyBlock (word p s h seed app) 16).drop (phase p h) ++ old).length % 2 = 0) :
    let start := (nearyBlock (word p s h seed app) 16).drop (phase p h) ++ old
    let finish := (old ++ ([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten)).drop
      (phase p ((h+1)%p))
    finish.length % 2 = 0 ∧ ∀ i state, i < s →
      fifoRun (20*p) (binaryProduction (word p s h seed app)) i start state →
      state.head? = some .c → state.length % 2 = 0 := by
  have hrow : (oneRow s h h app).length = s :=
    oneRow_length s h h app (by omega) hbound (by intros; contradiction)
  have hread := one_block_samples p s h h seed app hp hhp (by omega) hbound (by intros; contradiction)
  have hemit : emit (word p s h seed app) (oneRow s h h app) =
      [Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten := by
    simpa [oneRow] using repaired_halt_emission (word p s h seed app) s
  have result := physical_block_parity p s h h 16 seed app (oneRow s h h app) old _
    hp hhp (by omega) (by omega) (by simpa [show h ≠ 0 by omega] using hrow)
    (by simpa [show h ≠ 0 by omega] using hread) hemit
    (by simp only [oneRow, ite_true]; exact EvenRuns.bb (evenRuns_cs _)) hstart
  simpa [hrow] using result

theorem neutral_parity (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (old : List Sym) (hp : 0 < p) (hm : m < p) (hs : 20*p ≤ s)
    (hstart : ((word p s h seed app).drop (phase p m) ++ old).length % 2 = 0) :
    let start := (word p s h seed app).drop (phase p m) ++ old
    let finish := (old ++ (List.replicate s (word p s h seed app)).flatten).drop (phase p m)
    finish.length % 2 = 0 ∧ ∀ i state, i < s →
      fifoRun (20*p) (binaryProduction (word p s h seed app)) i start state →
      state.head? = some .c → state.length % 2 = 0 := by
  dsimp
  let u := word p s h seed app
  let obj := u.drop (phase p m)
  have phase : phase p m < 20*p := Nat.mod_lt _ (by omega)
  have lower : (s-1)*(20*p) < obj.length := by
    simp only [obj, List.length_drop, u, word_length]
    have hmul := Nat.mul_le_mul_right (20*p) (show (s-1)+1 ≤ s by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hmul
    have eq : s*(20*p) = (s-1)*(20*p) + 20*p := by
      have x := congrArg (fun n => n*(20*p)) (Nat.sub_add_cancel (show 1 ≤ s by omega))
      simpa [Nat.add_mul] using x.symm
    omega
  have run := neutral_suffix p s h m seed app old hp hm hs
  have rr := readRun_row (20*p) u obj old (List.replicate s Sym.c) _ (by omega)
    (by simp; omega) (by simpa using lower)
    (by simpa [obj, u] using neutral_samples p s h m seed app hp hm)
    (by simpa [obj, u] using run)
  have out := readRun_even_segment (20*p) u (List.replicate s Sym.c) (obj ++ old) _
    (by simp [Nat.mul_mod]) (by simp [u, word_length, Nat.mul_mod]) hstart
    (evenRuns_cs s) rr
  simpa [obj, u] using out


/-- In shifted-grid cleanup every nonterminal head is b; hence there are no
nonterminal c-reads, irrespective of queue-length parity. -/
theorem shifted_cleanup_no_c (β : Nat) (u w v : List Sym) (n : Nat)
    (hβ : 0 < β) (hmod : β % 4 = 0)
    (samples : ∀ k, k*β < w.length → w[k*β]? = some .b)
    (run : fifoRun β (binaryProduction u) n w v)
    (nonterminal : β ≤ v.length) : v.head? = some .b := by
  obtain ⟨out, ex, allb⟩ := shifted_run_suffix β u hβ hmod run samples
  have hv : v[0]? = some Sym.b := by
    by_cases old : n*β < w.length
    · rw [ex, List.getElem?_append_left]
      · rw [List.getElem?_drop]
        simpa using samples n old
      · simp [List.length_drop]; omega
    · have empt : w.drop (n*β) = [] := List.drop_eq_nil_of_le (by omega)
      have mem : ∃ a rest, out = a :: rest := by
        have pos : 0 < out.length := by rw [ex, empt] at nonterminal; simp at nonterminal; omega
        cases out with
        | nil => simp at pos
        | cons a rest => exact ⟨a, rest, rfl⟩
      obtain ⟨a, rest, eq⟩ := mem
      have ab : a = Sym.b := allb a (by rw [eq]; simp)
      rw [ex, empt, eq, ab]
      rfl
  cases v <;> simpa using hv

theorem marker_cleanup_no_c (p s h q : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hq : q < p) (out : List Atom)
    (n : Nat) {v : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten) ++
        atomQueue (word p s h seed app) out).drop (phase p q)) v)
    (nonterminal : 20*p ≤ v.length) : v.head? = some .b := by
  exact shifted_cleanup_no_c (20*p) _ _ v n (by omega) (by simp [Nat.mul_mod])
    (marker_endpoint_samples_b p s h q seed app hp hq out) run nonterminal

/-- Every actual c-read strictly within the first startup-row traversal has
an even physical queue length; no source scheduling hypothesis is used. -/
theorem startup_c_read_even (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p ≤ s+4)
    (n : Nat) (hn : n < s-1) {w : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) w)
    (head : w.head? = some .c) : w.length % 2 = 0 := by
  obtain ⟨reads, hlen, rr⟩ := fifoRun_has_reads (20*p) _ run
  let row := (inputRow (20*p) s seed).drop 1
  have hrow : (inputRow (20*p) s seed).length = s :=
    inputRow_length _ _ _ (by omega) hseed hsize
  have cover : reads.length * (20*p) ≤
      ((word p s h seed app).drop (20*p)).length := by
    rw [hlen, List.length_drop, word_length]
    have hmul := Nat.mul_le_mul_right (20*p) (show n+1 ≤ s by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have samples := readRun_old_samples (20*p) _ rr (by omega) cover
  have eqtake : reads = row.take n := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · have r := samples i (by omega)
      have t := input_samples p s h seed app hp (by omega) hrow i (by omega)
      simp only [List.getElem?_take, hi, ↓reduceIte]
      exact r.trans t
    · have rrnone : reads[i]? = none := List.getElem?_eq_none (by omega)
      simp [List.getElem?_take, hi, rrnone]
  have suffix := fifo_run_suffix (20*p) _ run
  obtain ⟨out, eq⟩ := suffix
  have oldpos : n*(20*p) < ((word p s h seed app).drop (20*p)).length := by
    rw [List.length_drop, word_length]
    have hmul := Nat.mul_le_mul_right (20*p) (show n+2 ≤ s by omega)
    simp only [Nat.add_mul] at hmul
    have hb : 0 < 20*p := by omega
    omega
  have sample : w[0]? = ((word p s h seed app).drop (20*p))[n*(20*p)]? := by
    rw [eq, List.getElem?_append_left]
    · simp [List.getElem?_drop]
    · simp only [List.length_drop] at oldpos ⊢; omega
  have hw0 : w[0]? = some .c := by cases w <;> simpa using head
  have rowc : row[n]? = some .c := by
    have ts := input_samples p s h seed app hp (by omega) hrow n hn
    rw [sample] at hw0
    exact ts.symm.trans hw0
  have count := startup_row_before_c p s seed hseed n rowc
  have parity := table_read_parity_accounting p s h seed app rr
  rw [eqtake] at parity
  exact parity.trans count


/-- Every ordinary sampled row, including the restored leading b at m=0,
has even b-runs. Empty zero appendants are excluded only at m=0. -/
theorem padding_samples_evenRuns (p s m : Nat) (hp : 0 < p) :
    EvenRuns (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) := by
  by_cases hm : m = 0
  · subst m
    have starts : ∃ xs, paddingWord p = .b :: xs := by
      cases p with
      | zero => omega
      | succ p => exact ⟨_, rfl⟩
    simp only [ite_true, paddingRow]
    change EvenRuns ((.b :: (paddingWord p).drop 1) ++ _)
    have eq : .b :: (paddingWord p).drop 1 = paddingWord p := by
      obtain ⟨xs, hx⟩ := starts
      rw [hx]; rfl
    rw [eq]
    exact evenRuns_append (paddingWord_evenRuns p) (evenRuns_cs _)
  · simp only [hm, ite_false, paddingRow]
    exact evenRuns_append (paddingWord_evenRuns p) (evenRuns_cs _)

theorem one_samples_evenRuns (s h m : Nat) (app : Nat → List Bool)
    (hmh : m ≠ h) (hzero : m = 0 → app m ≠ []) :
    EvenRuns (if m = 0 then .b :: oneRow s h m app else oneRow s h m app) := by
  by_cases hm : m = 0
  · subst m
    obtain ⟨xs, hx⟩ := shortWord_starts_b (app 0) (hzero rfl)
    simp only [ite_true, oneRow, hmh, ite_false]
    change EvenRuns ((.b :: (shortWord (app 0)).drop 1) ++ _)
    have eq : .b :: (shortWord (app 0)).drop 1 = shortWord (app 0) := by
      rw [hx]; rfl
    rw [eq]
    exact evenRuns_append (shortWord_evenRuns _) (evenRuns_cs _)
  · simp only [hm, ite_false, oneRow, hmh]
    exact evenRuns_append (shortWord_evenRuns _) (evenRuns_cs _)

theorem exceptional_samples_evenRuns (s h : Nat) (app : Nat → List Bool) :
    EvenRuns (oneRow s h h app) := by
  simp only [oneRow, ite_true]
  exact EvenRuns.bb (evenRuns_cs _)

#print axioms exceptional_block_parity
#print axioms marker_cleanup_no_c
#print axioms shifted_cleanup_no_c
#print axioms neutral_parity
#print axioms physical_block_parity
#print axioms startup_completion_parity
#print axioms readRun_row
#print axioms readRun_even_segment
#print axioms startup_row_restored
#print axioms padding_samples_evenRuns
#print axioms one_samples_evenRuns
#print axioms exceptional_samples_evenRuns
#print axioms startup_c_read_even
#print axioms startup_row_before_c
#print axioms readRun_old_samples
#print axioms evenRuns_before_c
#print axioms shortWord_evenRuns
#print axioms paddingWord_evenRuns
#print axioms fifoRun_has_reads
#print axioms readRun_length_parity
#print axioms table_read_parity_accounting
end NearyPCP4.Table1
