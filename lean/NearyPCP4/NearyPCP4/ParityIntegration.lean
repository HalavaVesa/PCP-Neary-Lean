import NearyPCP4.CReadParity

/-! Composition of physical runs carrying parity at every internal c-read.
The endpoint condition is deliberately explicit: it is not an assumption
about an arbitrary reachable trace. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.Table1
open NearyPCP4

def ParityRun (β : Nat) (u : List Sym) (n : Nat) (w v : List Sym) : Prop :=
  fifoRun β (binaryProduction u) n w v ∧ v.length % 2 = 0 ∧
  ∀ i x, i < n → fifoRun β (binaryProduction u) i w x →
    x.head? = some .c → x.length % 2 = 0

theorem parityRun_zero (β : Nat) (u w : List Sym) (even : w.length % 2 = 0) :
    ParityRun β u 0 w w := by
  exact ⟨fifoRun.zero _, even, by intros; omega⟩

theorem parityRun_append (β : Nat) (u : List Sym) {n k : Nat} {w v z : List Sym}
    (left : ParityRun β u n w v) (right : ParityRun β u k v z) :
    ParityRun β u (n+k) w z := by
  refine ⟨fifoRun_append β _ left.1 right.1, right.2.1, ?_⟩
  intro i x hi r hc
  by_cases h : i < n
  · exact left.2.2 i x h r hc
  · have tail := fifoRun_prefix β (binaryProduction u) left.1 r (by omega)
    exact right.2.2 (i-n) x (by omega) tail hc

/-- Prefixes of a parity-certified run inherit every internal c-read.
Endpoint parity is not asserted: a prefix may end between paired b reads. -/
theorem parityRun_prefix_c (β : Nat) (u : List Sym) {n k : Nat} {w v x : List Sym}
    (full : ParityRun β u n w v) (pref : fifoRun β (binaryProduction u) k w x)
    (hk : k < n) (hc : x.head? = some .c) : x.length % 2 = 0 :=
  full.2.2 k x hk pref hc

/-- An ordinary atom with an arbitrary waiting suffix, including its final
crossing, has even endpoint and aligned internal c-reads. -/
theorem old_atom_step_parity (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (m m' : Nat) (a : Atom) (out : List Atom) (waiting : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (st : AtomStep p s h app m [a] m' out)
    (even : ((atomWord (word p s h seed app) a).drop (phase p m) ++ waiting).length % 2 = 0) :
    ∃ n, 0 < n ∧ ParityRun (20*p) (word p s h seed app) n
      ((atomWord (word p s h seed app) a).drop (phase p m) ++ waiting)
      ((waiting ++ atomQueue (word p s h seed app) out).drop (phase p m')) := by
  let u := word p s h seed app
  cases st with
  | neutral m =>
    have hr := neutral_suffix p s h m seed app waiting hp hm (by omega)
    have par := neutral_parity p s h m seed app waiting hp hm (by omega) (by simpa [atomWord, u] using even)
    exact ⟨s, by omega, by simpa [ParityRun, atomWord, atomQueue, List.flatMap_replicate, u] using And.intro hr par⟩
  | epsilon m =>
    have hlen : (if m = 0 then .b :: paddingRow p s m else paddingRow p s m).length =
        s + (if m = 0 then 1 else 0) := by
      have hh := paddingRow_length p s m hp hs
      split <;> simp [hh]
    have hr := physical_block_suffix p s h m 8 seed app
      (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) waiting
      (atomQueue u (List.replicate p .epsilon ++ List.replicate
        (if m = 0 then s-21*p+1 else s-21*p) .neutral)) hp hm (by omega) (by omega) hlen
      (epsilon_block_samples p s h m seed app hp hm hs) (atom_emit_padding u p s m hp)
    have par := physical_block_parity p s h m 8 seed app _ waiting _ hp hm (by omega) (by omega) hlen
      (epsilon_block_samples p s h m seed app hp hm hs) (atom_emit_padding u p s m hp)
      (padding_samples_evenRuns p s m hp) (by simpa [atomWord, u] using even)
    exact ⟨s + (if m = 0 then 1 else 0), by split <;> omega,
      by simpa [ParityRun, atomWord, u, hlen] using And.intro hr par⟩
  | zero m =>
    have hlen : (if m = 0 then .b :: paddingRow p s m else paddingRow p s m).length =
        s + (if m = 0 then 1 else 0) := by
      have hh := paddingRow_length p s m hp hs
      split <;> simp [hh]
    have hr := physical_block_suffix p s h m 12 seed app
      (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) waiting
      (atomQueue u (List.replicate p .epsilon ++ List.replicate
        (if m = 0 then s-21*p+1 else s-21*p) .neutral)) hp hm (by omega) (by omega) hlen
      (zero_block_samples p s h m seed app hp hm hs) (atom_emit_padding u p s m hp)
    have par := physical_block_parity p s h m 12 seed app _ waiting _ hp hm (by omega) (by omega) hlen
      (zero_block_samples p s h m seed app hp hm hs) (atom_emit_padding u p s m hp)
      (padding_samples_evenRuns p s m hp) (by simpa [atomWord, u] using even)
    exact ⟨s + (if m = 0 then 1 else 0), by split <;> omega,
      by simpa [ParityRun, atomWord, u, hlen] using And.intro hr par⟩
  | one m ne =>
    have hwrap : m = 0 → app m ≠ [] := by intro he; simpa [he] using hzero
    have hlen : (if m = 0 then .b :: oneRow s h m app else oneRow s h m app).length =
        s + (if m = 0 then 1 else 0) := by
      have hh := oneRow_length s h m app (by omega) (hbound m) (by intro hz _; exact hwrap hz)
      split <;> simp [hh]
    have hr := physical_block_suffix p s h m 16 seed app
      (if m = 0 then .b :: oneRow s h m app else oneRow s h m app) waiting
      (atomQueue u ((app m).map Atom.bit ++ List.replicate
        (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral))
      hp hm (by omega) (by omega) hlen
      (one_block_samples p s h m seed app hp hm (by omega) (hbound m) (by intro hz _; exact hwrap hz))
      (atom_emit_one u s h m app ne hwrap)
    have par := physical_block_parity p s h m 16 seed app _ waiting _ hp hm (by omega) (by omega) hlen
      (one_block_samples p s h m seed app hp hm (by omega) (hbound m) (by intro hz _; exact hwrap hz))
      (atom_emit_one u s h m app ne hwrap) (one_samples_evenRuns s h m app ne hwrap)
      (by simpa [atomWord, u] using even)
    exact ⟨s + (if m = 0 then 1 else 0), by split <;> omega,
      by simpa [ParityRun, atomWord, u, hlen] using And.intro hr par⟩

/-- Every ordinary atomic transition is one singleton transition followed
by the untouched suffix. -/
theorem atom_step_decompose (p s h : Nat) (app : Nat → List Bool)
    {m q : Nat} {xs ys : List Atom} (st : AtomStep p s h app m xs q ys) :
    ∃ a rest out, xs = a :: rest ∧ ys = rest ++ out ∧
      AtomStep p s h app m [a] q out := by
  cases st with
  | neutral rest => exact ⟨.neutral, rest, _, rfl, rfl, AtomStep.neutral _ []⟩
  | epsilon rest => exact ⟨.epsilon, rest, _, rfl, rfl, AtomStep.epsilon _ []⟩
  | zero rest => exact ⟨.bit false, rest, _, rfl, rfl, AtomStep.zero _ []⟩
  | one rest ne => exact ⟨.bit true, rest, _, rfl, rfl, AtomStep.one _ [] ne⟩

theorem atom_step_parity (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    {m q : Nat} {xs ys : List Atom} (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (st : AtomStep p s h app m xs q ys)
    (even : ((atomQueue (word p s h seed app) xs).drop (phase p m)).length % 2 = 0) :
    ∃ n, 0 < n ∧ ParityRun (20*p) (word p s h seed app) n
      ((atomQueue (word p s h seed app) xs).drop (phase p m))
      ((atomQueue (word p s h seed app) ys).drop (phase p q)) := by
  obtain ⟨a, rest, out, rfl, rfl, single⟩ := atom_step_decompose p s h app st
  let u := word p s h seed app
  have ha : phase p m ≤ (atomWord u a).length :=
    Nat.le_of_lt (atom_length p s h m seed app a hp (by omega))
  have eq : (atomQueue u (a :: rest)).drop (phase p m) =
      (atomWord u a).drop (phase p m) ++ atomQueue u rest := by
    simp [atomQueue, List.drop_append, Nat.sub_eq_zero_of_le ha]
  have e : ((atomWord u a).drop (phase p m) ++ atomQueue u rest).length % 2 = 0 := by
    rw [← eq]; exact even
  obtain ⟨n, pos, run⟩ := old_atom_step_parity p s h seed app m q a out (atomQueue u rest)
    hp hm hs hbound hzero single e
  refine ⟨n, pos, ?_⟩
  simpa [← eq, atomQueue_append, u] using run

/-- All finite ordinary atomic runs record each physical c-read, and their
physical duration is at least the number of atomic transitions. -/
theorem atom_run_parity (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    {n m q : Nat} {xs ys : List Atom} (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (run : AtomRun p s h app n m xs q ys)
    (even : ((atomQueue (word p s h seed app) xs).drop (phase p m)).length % 2 = 0) :
    ∃ k, n ≤ k ∧ ParityRun (20*p) (word p s h seed app) k
      ((atomQueue (word p s h seed app) xs).drop (phase p m))
      ((atomQueue (word p s h seed app) ys).drop (phase p q)) := by
  induction run with
  | zero => exact ⟨0, by omega, parityRun_zero _ _ _ even⟩
  | @cons n m q r xs ys zs st tail ih =>
    obtain ⟨k, pos, first⟩ := atom_step_parity p s h seed app hp hm hs hbound hzero st even
    have hq := atom_step_bounds p s h app m q xs ys hp hm st
    obtain ⟨j, lower, last⟩ := ih hq first.2.1
    exact ⟨k+j, by omega, parityRun_append _ _ first last⟩

/-- Old-only traversal preserves parity through silent atoms and crossing
reads even with a marker or any other physical suffix waiting behind it. -/
theorem old_traversal_parity (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    {m q : Nat} {old out : List Atom} (waiting : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (run : OldTraversal p s h app m old q out)
    (even : ((atomQueue (word p s h seed app) old ++ waiting).drop (phase p m)).length % 2 = 0) :
    ∃ n, ParityRun (20*p) (word p s h seed app) n
      ((atomQueue (word p s h seed app) old ++ waiting).drop (phase p m))
      ((waiting ++ atomQueue (word p s h seed app) out).drop (phase p q)) := by
  induction run generalizing waiting with
  | nil m => exact ⟨0, by simpa [atomQueue] using parityRun_zero (20*p) (word p s h seed app) (waiting.drop (phase p m)) (by simpa [atomQueue] using even)⟩
  | @cons m q r a xs out more st tail ih =>
    let u := word p s h seed app
    have ha : phase p m ≤ (atomWord u a).length :=
      Nat.le_of_lt (atom_length p s h m seed app a hp (by omega))
    have eq : (atomQueue u (a :: xs) ++ waiting).drop (phase p m) =
        (atomWord u a).drop (phase p m) ++ (atomQueue u xs ++ waiting) := by
      simp [atomQueue, List.drop_append, Nat.sub_eq_zero_of_le ha, List.append_assoc]
    obtain ⟨n, _, first⟩ := old_atom_step_parity p s h seed app m q a out
      (atomQueue u xs ++ waiting) hp hm hs hbound hzero st (by rw [← eq]; exact even)
    have hq := atom_step_bounds p s h app m q [a] out hp hm st
    have e : ((atomQueue u xs ++ (waiting ++ atomQueue u out)).drop (phase p q)).length % 2 = 0 := by
      simpa [List.append_assoc] using first.2.1
    obtain ⟨k, last⟩ := ih (waiting ++ atomQueue u out) hq e
    have last' : ParityRun (20*p) u k
        ((atomQueue u xs ++ waiting ++ atomQueue u out).drop (phase p q))
        ((waiting ++ atomQueue u out ++ atomQueue u more).drop (phase p r)) := by
      simpa [u, List.append_assoc] using last
    have both := parityRun_append (20*p) u first last'
    refine ⟨n+k, ?_⟩
    simpa [← eq, u, atomQueue_append, List.append_assoc] using both

/-- Traverse all startup neutral copies without losing parity at their
individual boundaries. -/
theorem neutral_iterate_parity (p s h m n : Nat) (seed : List Bool) (app : Nat → List Bool)
    (old : List Sym) (hp : 0 < p) (hm : m < p) (hs : 20*p ≤ s)
    (even : (((List.replicate n (word p s h seed app)).flatten ++ old).drop (phase p m)).length % 2 = 0) :
    ParityRun (20*p) (word p s h seed app) (n*s)
      (((List.replicate n (word p s h seed app)).flatten ++ old).drop (phase p m))
      ((old ++ (List.replicate (n*s) (word p s h seed app)).flatten).drop (phase p m)) := by
  let u := word p s h seed app
  have hu : phase p m ≤ u.length := by
    have hp' : phase p m < 20*p := Nat.mod_lt _ (by omega)
    rw [show u = word p s h seed app from rfl, word_length]
    have hh : 20*p ≤ s*(20*p) := by
      simpa using Nat.mul_le_mul_right (20*p) (show 1 ≤ s by omega)
    omega
  induction n generalizing old with
  | zero => simpa using parityRun_zero (20*p) u (old.drop (phase p m)) (by simpa using even)
  | succ n ih =>
    have hstart : ((List.replicate (n+1) u).flatten ++ old).drop (phase p m) =
        u.drop (phase p m) ++ ((List.replicate n u).flatten ++ old) := by
      simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, List.drop_append,
        Nat.sub_eq_zero_of_le hu, Nat.zero_sub, List.drop_zero]
    have e : (u.drop (phase p m) ++ ((List.replicate n u).flatten ++ old)).length % 2 = 0 := by
      rw [← hstart]; exact even
    have nr := neutral_suffix p s h m seed app ((List.replicate n u).flatten ++ old) hp hm hs
    have np := neutral_parity p s h m seed app ((List.replicate n u).flatten ++ old) hp hm hs e
    have first : ParityRun (20*p) u s _ _ := ⟨nr, np⟩
    have emid : (((List.replicate n u).flatten ++ (old ++ (List.replicate s u).flatten)).drop (phase p m)).length % 2 = 0 := by
      simpa [List.append_assoc] using first.2.1
    have last := ih (old ++ (List.replicate s u).flatten) emid
    have last' : ParityRun (20*p) u (n*s)
        ((((List.replicate n u).flatten ++ old) ++ (List.replicate s u).flatten).drop (phase p m))
        (((old ++ (List.replicate s u).flatten) ++ (List.replicate (n*s) u).flatten).drop (phase p m)) := by
      simpa [u, List.append_assoc] using last
    have both := parityRun_append (20*p) u first last'
    have hcat : (List.replicate s u).flatten ++ (List.replicate (n*s) u).flatten =
        (List.replicate ((n+1)*s) u).flatten := by
      have hrepl : ∀ x y : Nat, List.replicate x u ++ List.replicate y u = List.replicate (x+y) u := by
        intro x y
        induction x with
        | zero => simp
        | succ x ih => simp [List.replicate_succ, ih, Nat.succ_add]
      rw [← List.flatten_append, hrepl]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    simpa [hstart, Nat.succ_mul, Nat.add_comm, u, List.append_assoc, hcat] using both

/-- The entire exact startup, including completion and all neutral padding,
is a certified physical run. -/
theorem startup_parity (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 20*p+1 ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length+20*p+1 ≤ s+4) :
    let u := word p s h seed app
    let t := s+4-(21*seed.length+20*p)
    let xs := seed.map Atom.bit ++ List.replicate (t*s) Atom.neutral
    ParityRun (20*p) u (s+t*s) (u.drop (20*p))
      ((atomQueue u xs).drop (phase p 0)) := by
  dsimp only
  let u := word p s h seed app
  let t := s+4-(21*seed.length+20*p)
  let blocks := seed.flatMap (fun v => nearyBlock u (if v then 16 else 12))
  obtain ⟨mid, firstRun, even, inside⟩ := startup_completion_parity p s h seed app hp hs hseed hsize
  have first : ParityRun (20*p) u s (u.drop (20*p)) mid := ⟨firstRun, even, inside⟩
  -- Identify the completion endpoint with the start of the neutral iteration.
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hu : 4 ≤ u.length := by
    rw [show u = word p s h seed app from rfl, word_length]
    have hm := Nat.mul_le_mul_right (20*p) (show 1 ≤ s by omega)
    simp only [Nat.one_mul] at hm
    omega
  have hends : ∃ xs, blocks = xs ++ [.b] := by
    obtain ⟨xs, hxs⟩ := shortWord_ends_b seed hseed
    have he := emit_shortWord u seed
    rw [hxs, emit_append] at he
    refine ⟨emit u xs, ?_⟩
    simpa [blocks, emit, binaryProduction] using he.symm
  have restore : blocks.dropLast ++ [.b] = blocks := by
    obtain ⟨xs, hxs⟩ := hends
    rw [hxs, List.dropLast_concat]
  have hr := startup_exact p s h seed app hp hs hseed (by omega)
  change fifoRun (20*p) (binaryProduction u) (s-1) (u.drop (20*p))
    (List.replicate (20*p-4) .b ++ (List.replicate t u).flatten ++ blocks.dropLast) at hr
  rw [hn, List.replicate_succ, List.flatten_cons] at hr
  let rest := (List.replicate n u).flatten ++ blocks.dropLast
  have hr' : fifoRun (20*p) (binaryProduction u) (s-1) (u.drop (20*p))
      (List.replicate (20*p-4) .b ++ u ++ rest) := by simpa [rest, List.append_assoc] using hr
  have one : fifoRun (20*p) (binaryProduction u) 1 _ (u.drop 4 ++ rest ++ [.b]) :=
    fifoRun.cons (initial_completion_b (20*p) u rest (by omega) hu) (fifoRun.zero _)
  have firstExact : fifoRun (20*p) (binaryProduction u) s (u.drop (20*p))
      (((List.replicate t u).flatten ++ blocks).drop 4) := by
    rw [hn, List.replicate_succ, List.flatten_cons, List.append_assoc, List.drop_append,
      Nat.sub_eq_zero_of_le hu, List.drop_zero]
    simpa [rest, List.append_assoc, restore, Nat.sub_add_cancel (show 1 ≤ s by omega)] using
      fifoRun_append (20*p) (binaryProduction u) hr' one
  have same := fifoRun_prefix (20*p) (binaryProduction u) firstRun firstExact (by omega)
  have same0 : fifoRun (20*p) (binaryProduction u) 0 mid
      (((List.replicate t u).flatten ++ blocks).drop 4) := by simpa using same
  cases same0
  have pad := neutral_iterate_parity p s h 0 t seed app blocks hp (by omega) (by omega)
    (by simpa [phase_zero p hp] using even)
  have pad' : ParityRun (20*p) u (t*s)
      (((List.replicate t u).flatten ++ blocks).drop 4)
      ((blocks ++ (List.replicate (t*s) u).flatten).drop 4) := by
    simpa [u, phase_zero p hp] using pad
  have both := parityRun_append (20*p) u first pad' 
  simpa [u, blocks, phase_zero p hp, atomQueue, atomWord, List.flatMap_append,
    List.flatMap_map, List.flatMap_replicate] using both

theorem startup_atom_run_parity (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    {n m : Nat} {ys : List Atom} (hp : 0 < p) (hs : 21*p ≤ s)
    (hseed : seed ≠ []) (hsize : 21*seed.length+20*p+1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (run : AtomRun p s h app n 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral) m ys) :
    ∃ k, n ≤ k ∧ ParityRun (20*p) (word p s h seed app) k
      ((word p s h seed app).drop (20*p))
      ((atomQueue (word p s h seed app) ys).drop (phase p m)) := by
  have start := startup_parity p s h seed app hp (by omega) hseed hsize
  obtain ⟨k, lower, last⟩ := atom_run_parity p s h seed app hp (by omega) hs hbound hzero run start.2.1
  exact ⟨s+(s+4-(21*seed.length+20*p))*s+k, by omega, parityRun_append _ _ start last⟩

/-- All finite physical prefixes, including those of an infinite nonfiring
computation, are covered by arbitrarily long ordinary atomic runs. -/
theorem nonfiring_reachable_c_even (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hh : h < p) (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length+20*p+1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (hnofire : ¬ ∃ t tail, SourceRun p app t 0 seed h (true :: tail) ∧
      SourceNoEarlier p h app t 0 seed)
    (n : Nat) {w : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) w)
    (head : w.head? = some .c) : w.length % 2 = 0 := by
  obtain ⟨m, xs, arun⟩ := nonfiring_atomic_coverage p s h seed app hp hh hs hbound hzero hseed hnofire (n+1)
  obtain ⟨k, lower, full⟩ := startup_atom_run_parity p s h seed app hp hs hseed hsize hbound hzero arun
  exact parityRun_prefix_c _ _ full run (by omega) head

/-- In the nonfiring case, no parity or physical scheduler hypothesis is
needed for the reachable boundary. -/
theorem nonfiring_reachable_boundary (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hh : h < p) (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length+20*p+1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (hnofire : ¬ ∃ t tail, SourceRun p app t 0 seed h (true :: tail) ∧
      SourceNoEarlier p h app t 0 seed)
    (n : Nat) {w : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) w) (len : 20*p ≤ w.length) :
    w[20*p-1]? = some .b := by
  apply table_boundary_of_c_alignment p s h seed app hp n run ?_ len
  intro j x hj pref hc
  have post := fifoRun_prefix (20*p) (binaryProduction (word p s h seed app)) pref run (by omega)
  have xl : 20*p ≤ x.length := by
    cases he : n-j with
    | zero => omega
    | succ k =>
      rw [he] at post
      cases post with
      | cons st tail => exact st.choose_spec.choose_spec.2.1
  have ev := nonfiring_reachable_c_even p s h seed app hp hh hs hseed hsize hbound hzero hnofire j pref hc
  simp only [List.length_drop]
  have eb : (20*p)%2 = 0 := by simp [Nat.mul_mod]
  omega

/-- The first firing and all strictly safe old material, including silent
crossings, form one parity-certified run from the actual startup. -/
theorem source_firing_traverses_old_parity (p s h t : Nat) (seed r : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : 0 < h) (hhp : h < p)
    (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length+20*p+1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (first : CyclicQuietRun p h app t 0 seed h (true :: r))
    (safe : ∀ replacement, SourceNoEarlier p h app r.length ((h+1)%p) (r ++ replacement)) :
    ∃ steps q out, q < p ∧ ParityRun (20*p) (word p s h seed app) steps
      ((word p s h seed app).drop (20*p))
      ((([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten) ++
        atomQueue (word p s h seed app) out).drop (phase p q)) := by
  obtain ⟨k, qs, hr, hb⟩ := cyclic_quiet_packet_run p s h 0 h t app seed (true :: r)
    (startupPackets s p seed) hp (by omega) (startupPackets_bits p s seed) first
  obtain ⟨j, rest, ht, hbits⟩ := packet_firing_frontier_ordered p s h app qs r hp hhp hb
  have hall : AtomRun p s h app (k+j) 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral)
      h (.bit true :: packetQueue p rest) := by
    simpa [startupPackets_expand] using atomRun_append p s h app hr ht
  obtain ⟨steps, _, front⟩ := startup_atom_run_parity p s h seed app hp hs hseed hsize hbound hzero hall
  let u := word p s h seed app
  let marker := [Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten
  have hl : phase p h ≤ (nearyBlock u 16).length := by
    have hl' := Nat.le_of_lt (atom_length p s h h seed app (.bit true) hp (by omega))
    simpa [atomWord, u] using hl'
  have hc : (atomQueue u (.bit true :: packetQueue p rest)).drop (phase p h) =
      (nearyBlock u 16).drop (phase p h) ++ atomQueue u (packetQueue p rest) := by
    simp [atomQueue, atomWord, List.drop_append, Nat.sub_eq_zero_of_le hl]
  rw [hc] at front
  have fireRun := exceptional_block_traversal p s h seed app (atomQueue u (packetQueue p rest))
    hp hh hhp hs (hbound h)
  have firePar := exceptional_block_parity p s h seed app (atomQueue u (packetQueue p rest))
    hp hh hhp hs (hbound h) front.2.1
  have fire : ParityRun (20*p) u s
      ((nearyBlock u 16).drop (phase p h) ++ atomQueue u (packetQueue p rest))
      ((atomQueue u (packetQueue p rest) ++ marker).drop (phase p ((h+1)%p))) := by
    simpa [ParityRun, u, marker] using And.intro fireRun firePar
  have hsaf : oldSafe p h ((h+1)%p) (packetQueue p rest) := by
    apply packet_source_safety_to_old p h app hp rest ((h+1)%p) [] (Nat.mod_lt _ hp)
    intro replacement
    simpa [hbits] using safe replacement
  obtain ⟨q, out, old⟩ := old_safe_traversal p s h app ((h+1)%p) (packetQueue p rest) hsaf
  obtain ⟨z, residual⟩ := old_traversal_parity p s h seed app marker hp (Nat.mod_lt _ hp)
    hs hbound hzero old fire.2.1
  have hq := old_traversal_bounds p s h app hp old (Nat.mod_lt _ hp)
  exact ⟨steps+s+z, q, out, hq, parityRun_append _ _ (parityRun_append _ _ front fire) residual⟩

/-- Any nonterminal reachable c-read is aligned after a first firing: before
the marker use the certified run; thereafter the shifted grid reads only b. -/
theorem firing_reachable_c_even (p s h t : Nat) (seed r : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : 0 < h) (hhp : h < p)
    (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length+20*p+1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (first : CyclicQuietRun p h app t 0 seed h (true :: r))
    (safe : ∀ replacement, SourceNoEarlier p h app r.length ((h+1)%p) (r ++ replacement))
    (n : Nat) {w : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) w)
    (len : 20*p ≤ w.length) (head : w.head? = some .c) : w.length % 2 = 0 := by
  obtain ⟨steps, q, out, hq, full⟩ := source_firing_traverses_old_parity p s h t seed r app
    hp hh hhp hs hseed hsize hbound hzero first safe
  by_cases lt : n < steps
  · exact parityRun_prefix_c _ _ full run lt head
  · have suffix := fifoRun_prefix (20*p) (binaryProduction (word p s h seed app)) full.1 run (by omega)
    have hb := marker_cleanup_no_c p s h q seed app hp hq out (n-steps) suffix len
    rw [head] at hb
    contradiction

theorem firing_reachable_boundary (p s h t : Nat) (seed r : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : 0 < h) (hhp : h < p)
    (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length+20*p+1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (first : CyclicQuietRun p h app t 0 seed h (true :: r))
    (safe : ∀ replacement, SourceNoEarlier p h app r.length ((h+1)%p) (r ++ replacement))
    (n : Nat) {w : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) w) (len : 20*p ≤ w.length) :
    w[20*p-1]? = some .b := by
  apply table_boundary_of_c_alignment p s h seed app hp n run ?_ len
  intro j x hj pref hc
  have post := fifoRun_prefix (20*p) (binaryProduction (word p s h seed app)) pref run (by omega)
  have xl : 20*p ≤ x.length := by
    cases he : n-j with
    | zero => omega
    | succ k =>
      rw [he] at post
      cases post with
      | cons st tail => exact st.choose_spec.choose_spec.2.1
  have ev := firing_reachable_c_even p s h t seed r app hp hh hhp hs hseed hsize hbound hzero first safe j pref xl hc
  simp only [List.length_drop]
  have eb : (20*p)%2 = 0 := by simp [Nat.mul_mod]
  omega

/-- The only source-specific input is strict safety at the first firing;
the theorem splits nonfiring versus first firing itself. -/
theorem reachable_boundary_of_first_safety (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : 0 < h) (hhp : h < p)
    (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length+20*p+1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (safe : ∀ t r, CyclicQuietRun p h app t 0 seed h (true :: r) →
      ∀ replacement, SourceNoEarlier p h app r.length ((h+1)%p) (r ++ replacement))
    (n : Nat) {w : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) w) (len : 20*p ≤ w.length) :
    w[20*p-1]? = some .b := by
  by_cases fire : ∃ t tail, SourceRun p app t 0 seed h (true :: tail) ∧
      SourceNoEarlier p h app t 0 seed
  · obtain ⟨t, r, source, quiet⟩ := fire
    have first := source_no_earlier_to_quiet _ _ _ source quiet
    exact firing_reachable_boundary p s h t seed r app hp hh hhp hs hseed hsize hbound hzero first (safe t r first) n run len
  · exact nonfiring_reachable_boundary p s h seed app hp hhp hs hseed hsize hbound hzero fire n run len

/-- The same source-safety split yields c-read parity for every nonterminal
reachable physical state. -/
theorem reachable_c_even_of_first_safety (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : 0 < h) (hhp : h < p)
    (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length+20*p+1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (safe : ∀ t r, CyclicQuietRun p h app t 0 seed h (true :: r) →
      ∀ replacement, SourceNoEarlier p h app r.length ((h+1)%p) (r ++ replacement))
    (n : Nat) {w : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) w) (len : 20*p ≤ w.length)
    (head : w.head? = some .c) : w.length % 2 = 0 := by
  by_cases fire : ∃ t tail, SourceRun p app t 0 seed h (true :: tail) ∧
      SourceNoEarlier p h app t 0 seed
  · obtain ⟨t, r, source, quiet⟩ := fire
    have first := source_no_earlier_to_quiet _ _ _ source quiet
    exact firing_reachable_c_even p s h t seed r app hp hh hhp hs hseed hsize hbound hzero first (safe t r first) n run len head
  · exact nonfiring_reachable_c_even p s h seed app hp hhp hs hseed hsize hbound hzero fire n run head

#print axioms reachable_c_even_of_first_safety
#print axioms reachable_boundary_of_first_safety
#print axioms source_firing_traverses_old_parity
#print axioms startup_parity
#print axioms atom_run_parity
#print axioms old_traversal_parity
#print axioms nonfiring_reachable_boundary
#print axioms parityRun_append
#print axioms parityRun_prefix_c
end NearyPCP4.Table1
