import NearyPCP4.PhaseAlignment

namespace NearyPCP4

/-- FIFO successor is unique even at deletion number zero. -/
theorem fifoStep_deterministic {α : Type} (β : Nat) (prod : α → List α)
    {w x y : List α} (hx : fifoStep β prod w x) (hy : fifoStep β prod w y) : x = y := by
  obtain ⟨a, r, hw, _, hx⟩ := hx
  obtain ⟨b, t, hw', _, hy⟩ := hy
  rw [hw] at hw'
  have hab : a = b := (List.cons.inj hw').1
  rw [← hab] at hy
  exact hx.trans hy.symm

/-- Compare any two executions from the same queue, with the longer suffix exposed. -/
theorem fifoRun_prefix {α : Type} (β : Nat) (prod : α → List α)
    {n k : Nat} {w x y : List α} (hx : fifoRun β prod n w x)
    (hy : fifoRun β prod k w y) (h : n ≤ k) :
    fifoRun β prod (k-n) x y := by
  induction hx generalizing k y with
  | zero => simpa using hy
  | @cons n w v x st tail ih =>
    cases hy with
    | zero => omega
    | @cons k w v' y st' tail' =>
      have he := fifoStep_deterministic β prod st st'
      subst v'
      have ht := ih tail' (by omega)
      simpa using ht

/-- A short queue cannot have an outgoing physical step. -/
theorem fifo_short_stuck {α : Type} (β : Nat) (prod : α → List α)
    {w v : List α} (h : w.length < β) : ¬ fifoStep β prod w v := by
  rintro ⟨_, _, _, hl, _⟩
  omega

/-- Any short execution endpoint prevents a strictly longer execution from the same start. -/
theorem fifo_no_early_halt {α : Type} (β : Nat) (prod : α → List α)
    {n k : Nat} {w x y : List α} (rx : fifoRun β prod n w x)
    (ry : fifoRun β prod k w y) (hk : n < k) : β ≤ x.length := by
  have ht := fifoRun_prefix β prod rx ry (by omega)
  have he : k-n = (k-n-1)+1 := by omega
  rw [he] at ht
  cases ht with
  | cons st _ =>
    obtain ⟨_, _, _, hl, _⟩ := st
    exact hl

/-- One all-b step, including the exact-deletion boundary. -/
theorem all_b_step (β n : Nat) (u : List Sym) (hβ : 1 ≤ β) (hn : β ≤ n) :
    fifoStep β (binaryProduction u) (List.replicate n .b)
      (List.replicate (n-β+1) .b) := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨.b, List.replicate n .b, rfl, by simp; omega, ?_⟩
    change List.replicate (n+1-β+1) .b =
      (List.replicate (n+1) Sym.b).drop β ++ [Sym.b]
    rw [List.drop_replicate, List.replicate_succ']

/-- All-b queues at positive multiples of β-1 drain to exactly β-1 b's. -/
theorem all_b_drain_multiple (β k : Nat) (u : List Sym) (hβ : 2 ≤ β) :
    fifoRun β (binaryProduction u) k
      (List.replicate ((k+1)*(β-1)) .b) (List.replicate (β-1) .b) := by
  induction k with
  | zero => simpa using (fifoRun.zero (β := β) (prod := binaryProduction u)
        (List.replicate (β-1) .b))
  | succ k ih =>
    have hn : β ≤ (k+2)*(β-1) := by
      have hm : 2*(β-1) ≤ (k+2)*(β-1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hstep := all_b_step β ((k+2)*(β-1)) u (by omega) hn
    have he : (k+2)*(β-1)-β+1 = (k+1)*(β-1) := by
      have hh : (k+2)*(β-1) = (k+1)*(β-1)+(β-1) := by
        rw [show k+2 = (k+1)+1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    rw [he] at hstep
    exact fifoRun.cons hstep ih


/-- Every positive all-b queue terminates, without a congruence hypothesis. -/
theorem all_b_terminates (β n : Nat) (u : List Sym) (hβ : 2 ≤ β) (hn : 0 < n) :
    ∃ k r, 0 < r ∧ r < β ∧ fifoRun β (binaryProduction u) k
      (List.replicate n .b) (List.replicate r .b) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < β
    · exact ⟨0, n, hn, h, fifoRun.zero _⟩
    · have hle : β ≤ n := by omega
      have hless : n-β+1 < n := by omega
      obtain ⟨k, r, hr, hs, run⟩ := ih (n-β+1) hless (by omega)
      exact ⟨k+1, r, hr, hs, fifoRun.cons (all_b_step β n u (by omega) hle) run⟩

/-- With positive length and the manuscript's congruence, the terminal word
is exactly b^(β-1). -/
theorem all_b_terminates_exact (β n : Nat) (u : List Sym) (hβ : 2 ≤ β)
    (hn : 0 < n) (hdiv : (β-1) ∣ n) :
    ∃ k, fifoRun β (binaryProduction u) k (List.replicate n .b)
      (List.replicate (β-1) .b) := by
  obtain ⟨k, hk⟩ := hdiv
  have hpos : 0 < k := by
    cases k with
    | zero => simp at hk; omega
    | succ k => omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine ⟨j, ?_⟩
  have hr := all_b_drain_multiple β j u hβ
  simpa [hk, hj, Nat.mul_comm] using hr

namespace Table1

/-- The corrected exceptional row is actually traversed in any FIFO context.
The resulting spill is cut from the old residual followed by the exact emission. -/
theorem exceptional_block_traversal (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (old : List Sym)
    (hp : 0 < p) (hh : 0 < h) (hhp : h < p) (hs : 21*p ≤ s)
    (hbound : 21*(app h).length ≤ s) :
    fifoRun (20*p) (binaryProduction (word p s h seed app)) s
      ((nearyBlock (word p s h seed app) 16).drop (phase p h) ++ old)
      ((old ++ ([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten)).drop
        (phase p ((h+1)%p))) := by
  have hrow : (oneRow s h h app).length = s :=
    oneRow_length s h h app (by omega) hbound (by intros; contradiction)
  have hread := one_block_samples p s h h seed app hp hhp (by omega) hbound (by intros; contradiction)
  have hemit : emit (word p s h seed app) (oneRow s h h app) =
      [Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten := by
    simpa [oneRow] using repaired_halt_emission (word p s h seed app) s
  simpa [show h ≠ 0 by omega] using
    physical_block_suffix p s h h 16 seed app (oneRow s h h app) old _ hp hhp
      (by omega) (by omega) (by simpa [show h ≠ 0 by omega] using hrow)
      (by simpa [show h ≠ 0 by omega] using hread) hemit




/-- Every 2-mod-4 table track is b throughout. -/
theorem shifted_track_b (p s h i j : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hi : i < 20*p) (hmod : i % 4 = 2) (hj : j < s) :
    (word p s h seed app)[j*(20*p)+i]? = some Sym.b := by
  have hi0 : i ≠ 0 := by omega
  have h4 : i % 20 ≠ 4 := by omega
  have h8 : i % 20 ≠ 8 := by omega
  have h12 : i % 20 ≠ 12 := by omega
  have h16 : i % 20 ≠ 16 := by omega
  have ht : track p s h seed app i = List.replicate s .b := by
    simp [track, hi0, h4, h8, h12, h16]
  have he := word_track_sample p s h i j seed app hp hi hj (by rw [ht]; simp)
  simpa [ht, List.getElem?_replicate, hj] using he

/-- A two-letter excess shifts a zero-mod-four U read to a 2-mod-four track.
This arithmetic does not prove that the marker is reached. -/
theorem two_marker_shift_mod4 (i : Nat) (h : i % 4 = 0) : (i+2)%4 = 2 := by omega

/-- Counterexample for an arbitrary cyclic source: after its first firing,
the old residual can reach the exceptional index again before being consumed.
This source is not asserted to be the PCP5 compiled source. -/
theorem arbitrary_source_old_residual_refires :
    SourceRun 2 (fun _ => [false]) 1 0 [true,true,true,true] 1 [true,true,true,false] ∧
    SourceNoEarlier 2 1 (fun _ => [false]) 1 0 [true,true,true,true] ∧
    SourceRun 2 (fun _ => [false]) 2 1 [true,true,true,false] 1 [true,false,false,false] := by
  constructor
  · exact SourceRun.cons true [true,true,true] (SourceRun.zero _ _)
  constructor
  · intro k hk m xs run fire
    have : k = 0 := by omega
    subst k
    cases run
    exact Nat.noConfusion fire.1
  · exact SourceRun.cons true [true,true,false]
      (SourceRun.cons true [true,false,false] (SourceRun.zero _ _))

/-- If the old residual covers the spill, neither b of the new marker
is lost at the crossing. This is a length premise, not a reachability claim. -/
theorem exceptional_marker_preserved (old u : List Sym) (s spill : Nat)
    (h : spill ≤ old.length) :
    (old ++ ([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten)).drop spill =
      old.drop spill ++ [Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten := by
  simp [List.drop_append, Nat.sub_eq_zero_of_le h, List.append_assoc]

/-- A nonempty ordinary queue either fires or has an ordinary successor. -/
theorem atom_progress_or_fire (p s h : Nat) (app : Nat → List Bool)
    (m : Nat) (xs : List Atom) (hne : xs ≠ []) :
    AtomFires h m xs ∨ ∃ q ys, AtomStep p s h app m xs q ys := by
  cases xs with
  | nil => contradiction
  | cons a rest =>
    cases a with
    | neutral => exact Or.inr ⟨_, _, AtomStep.neutral m rest⟩
    | epsilon => exact Or.inr ⟨_, _, AtomStep.epsilon m rest⟩
    | bit b =>
      cases b with
      | false => exact Or.inr ⟨_, _, AtomStep.zero m rest⟩
      | true =>
        by_cases hm : m = h
        · exact Or.inl ⟨hm, rest, rfl⟩
        · exact Or.inr ⟨_, _, AtomStep.one m rest hm⟩

/-- Physical execution of n atomic steps takes at least n raw steps. -/
theorem atom_run_physical_lower (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (n m m' : Nat) (xs ys : List Atom) (w : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ [])
    (hrep : atomRepresents (word p s h seed app) p m xs w)
    (hrun : AtomRun p s h app n m xs m' ys) :
    ∃ steps final, n ≤ steps ∧ fifoRun (20*p) (binaryProduction (word p s h seed app)) steps w final ∧
      atomRepresents (word p s h seed app) p m' ys final := by
  induction hrun generalizing w with
  | zero => exact ⟨0, w, by omega, fifoRun.zero _, hrep⟩
  | @cons n m m1 m2 xs ys zs hstep htail ih =>
    obtain ⟨k, mid, hk, hphysical, hmid⟩ := atom_step_physical p s h seed app m m1 xs ys w
      hp hm hs hbound hzero hrep hstep
    have hnext : atomRepresents (word p s h seed app) p m1 ys mid :=
      ⟨atom_step_nonempty p s h app m m1 xs ys hp hs hbound hzero hstep, hmid⟩
    obtain ⟨j, final, hj, hrun, hfinal⟩ := ih mid (atom_step_bounds p s h app m m1 xs ys hp hm hstep) hnext
    exact ⟨k+j, final, by omega, fifoRun_append (20*p) _ hphysical hrun, hfinal⟩

theorem atom_run_nonempty (p s h : Nat) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 21*p ≤ s) (hbound : ∀ m, 21*(app m).length ≤ s)
    (hzero : app 0 ≠ []) {n m m' : Nat} {xs ys : List Atom}
    (run : AtomRun p s h app n m xs m' ys) (hne : xs ≠ []) : ys ≠ [] := by
  induction run with
  | zero => exact hne
  | cons st tail ih => exact ih (atom_step_nonempty p s h app _ _ _ _ hp hs hbound hzero st)

/-- If no source first firing exists, ordinary atomic executions have arbitrary length. -/
theorem nonfiring_atomic_coverage (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hh : h < p) (hs : 21*p ≤ s)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ []) (hseed : seed ≠ [])
    (hnofire : ¬ ∃ t tail, SourceRun p app t 0 seed h (true :: tail) ∧
      SourceNoEarlier p h app t 0 seed) :
    ∀ n, ∃ m xs, AtomRun p s h app n 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral) m xs := by
  let initial := seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) Atom.neutral
  have hne : initial ≠ [] := by simp [initial, hseed]
  have noatom : ∀ n m xs, AtomRun p s h app n 0 initial m xs → ¬ AtomFires h m xs := by
    intro n m xs run fire
    obtain ⟨em, rest, ex⟩ := fire
    subst m
    apply hnofire
    apply (startup_first_firing_iff p s h seed app hp hh).2
    exact ⟨n, xs, run, ⟨rfl, rest, ex⟩⟩
  intro n
  induction n with
  | zero => exact ⟨0, initial, AtomRun.zero _ _⟩
  | succ n ih =>
    obtain ⟨m, xs, run⟩ := ih
    have hne' : xs ≠ [] := atom_run_nonempty p s h app hp hs hbound hzero run hne
    rcases atom_progress_or_fire p s h app m xs hne' with fire | ⟨q, ys, step⟩
    · exact False.elim (noatom n m xs run fire)
    · have one := AtomRun.cons step (AtomRun.zero _ _)
      exact ⟨q, ys, by simpa using (atomRun_append p s h app run one)⟩

/-- A nonfiring source cannot have any short raw FIFO endpoint, even after
its source queue becomes empty: neutral and padding material still progresses. -/
theorem startup_nonfiring_no_raw_halt (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hh : h < p) (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ [])
    (hnofire : ¬ ∃ t tail, SourceRun p app t 0 seed h (true :: tail) ∧
      SourceNoEarlier p h app t 0 seed) (k : Nat) (w : List Sym)
    (raw : fifoRun (20*p) (binaryProduction (word p s h seed app)) k
      ((word p s h seed app).drop (20*p)) w) : 20*p ≤ w.length := by
  obtain ⟨m, xs, arun⟩ := nonfiring_atomic_coverage p s h seed app hp hh hs hbound hzero hseed hnofire (k+1)
  have init := startup_atom_queue p s h seed app hp (by omega) hseed hsize
  let initial := seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) Atom.neutral
  have rep : atomRepresents (word p s h seed app) p 0 initial
      ((atomQueue (word p s h seed app) initial).drop (phase p 0)) := ⟨init.2.2, rfl⟩
  obtain ⟨j, final, hj, physical, _⟩ := atom_run_physical_lower p s h seed app (k+1) 0 m initial xs _
    hp (by omega) hs hbound hzero rep arun
  have full := fifoRun_append (20*p) _ init.1 physical
  exact fifo_no_early_halt (20*p) _ raw full (by omega)



/-- A source first firing constructs the physical prefix and executes the
exceptional block; neither a scheduler nor a physical witness is an input.
The result records the exact FIFO residual, not its subsequent behavior. -/
theorem source_first_firing_executes_exceptional (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : 0 < h) (hhp : h < p)
    (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ [])
    (t : Nat) (tail : List Bool)
    (source : SourceRun p app t 0 seed h (true :: tail))
    (safe : SourceNoEarlier p h app t 0 seed) :
    ∃ steps rest,
      atomBits rest = tail ∧
      fifoRun (20*p) (binaryProduction (word p s h seed app)) (steps+s)
        ((word p s h seed app).drop (20*p))
        ((atomQueue (word p s h seed app) rest ++
          ([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten)).drop
          (phase p ((h+1)%p))) ∧
      (∀ k w, k < steps+s → fifoRun (20*p) (binaryProduction (word p s h seed app)) k
        ((word p s h seed app).drop (20*p)) w → 20*p ≤ w.length) := by
  have quiet := source_no_earlier_to_quiet p h app source safe
  obtain ⟨n, rest, steps, _, hbits, physical⟩ :=
    startup_cyclic_firing_frontier p s h t seed tail app hp hhp hs hseed hsize hbound hzero quiet
  have hl := Nat.le_of_lt (atom_length p s h h seed app (.bit true) hp (by omega))
  change phase p h ≤ (nearyBlock (word p s h seed app) 16).length at hl
  have hc : (atomQueue (word p s h seed app) (.bit true :: rest)).drop (phase p h) =
      (nearyBlock (word p s h seed app) 16).drop (phase p h) ++
        atomQueue (word p s h seed app) rest := by
    simp [atomQueue, atomWord, List.drop_append, Nat.sub_eq_zero_of_le hl]
  rw [hc] at physical
  have exceptional := exceptional_block_traversal p s h seed app
    (atomQueue (word p s h seed app) rest) hp hh hhp hs (hbound h)
  have combined := fifoRun_append (20*p) _ physical exceptional
  refine ⟨steps, rest, hbits, combined, ?_⟩
  intro k w hk raw
  exact fifo_no_early_halt (20*p) _ raw combined hk

/-- Witness-free raw-halt reflection: any short endpoint forces first firing
in the ordinary source. It does not identify an arbitrary raw intermediate word. -/
theorem raw_halt_implies_source_firing (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hh : h < p) (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ [])
    (k : Nat) (w : List Sym)
    (raw : fifoRun (20*p) (binaryProduction (word p s h seed app)) k
      ((word p s h seed app).drop (20*p)) w) (short : w.length < 20*p) :
    ∃ t tail, SourceRun p app t 0 seed h (true :: tail) ∧
      SourceNoEarlier p h app t 0 seed := by
  apply Classical.byContradiction
  intro hn
  have hl := startup_nonfiring_no_raw_halt p s h seed app hp hh hs hseed hsize hbound hzero hn k w raw
  omega

end Table1

#print axioms fifoStep_deterministic
#print axioms fifoRun_prefix
#print axioms fifo_short_stuck
#print axioms fifo_no_early_halt
#print axioms all_b_step
#print axioms all_b_drain_multiple
#print axioms all_b_terminates
#print axioms all_b_terminates_exact
#print axioms Table1.exceptional_block_traversal
#print axioms Table1.shifted_track_b
#print axioms Table1.two_marker_shift_mod4
#print axioms Table1.arbitrary_source_old_residual_refires
#print axioms Table1.exceptional_marker_preserved
#print axioms Table1.atom_progress_or_fire
#print axioms Table1.atom_run_physical_lower
#print axioms Table1.nonfiring_atomic_coverage
#print axioms Table1.startup_nonfiring_no_raw_halt
#print axioms Table1.raw_halt_implies_source_firing
#print axioms Table1.source_first_firing_executes_exceptional
end NearyPCP4
