import NearyPCP4.HaltingCleanup

namespace NearyPCP4

/-- Congruence is invariant under every legal raw step, not only aligned ones. -/
theorem fifo_length_multiple_step (β : Nat) (u w v : List Sym)
    (hβ : 2 ≤ β) (huβ : β ≤ u.length) (hu : (β-1) ∣ u.length-β)
    (hw : (β-1) ∣ w.length)
    (st : fifoStep β (binaryProduction u) w v) : (β-1) ∣ v.length := by
  obtain ⟨a, r, eq, hl, hv⟩ := st
  have hlen : v.length = w.length - β + (binaryProduction u a).length := by
    rw [hv]; simp
  cases a with
  | b =>
    simp only [binaryProduction, List.length_cons, List.length_nil] at hlen
    have he : w.length - β + 1 = w.length - (β-1) := by omega
    rw [hlen, he]
    exact Nat.dvd_sub hw (Nat.dvd_refl _)
  | c =>
    simp only [binaryProduction] at hlen
    have he : w.length - β + u.length = w.length + (u.length-β) := by omega
    rw [hlen, he]
    exact Nat.dvd_add hw hu

/-- Arbitrary raw runs preserve divisibility, including intermediate crossings. -/
theorem fifo_length_multiple_run (β : Nat) (u : List Sym) (hβ : 2 ≤ β)
    (huβ : β ≤ u.length) (hu : (β-1) ∣ u.length-β)
    {n : Nat} {w v : List Sym} (hw : (β-1) ∣ w.length)
    (run : fifoRun β (binaryProduction u) n w v) : (β-1) ∣ v.length := by
  induction run with
  | zero => exact hw
  | cons st tail ih => exact ih (fifo_length_multiple_step β u _ _ hβ huβ hu hw st)

/-- Table 1 has the length and start congruence used on p. 15. -/
theorem Table1.raw_length_multiple (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hs : 1 ≤ s)
    (hsize : (20*p-1) ∣ s-1) {n : Nat} {v : List Sym}
    (run : fifoRun (20*p) (binaryProduction (Table1.word p s h seed app)) n
      ((Table1.word p s h seed app).drop (20*p)) v) : (20*p-1) ∣ v.length := by
  let β := 20*p
  have hβ : 2 ≤ β := by dsimp [β]; omega
  have hlen : (Table1.word p s h seed app).length = s*β := by
    simp [Table1.word_length, β]
  have huβ : β ≤ (Table1.word p s h seed app).length := by
    rw [hlen]; have := Nat.mul_le_mul_right β hs; simpa using this
  have hdiff : s*β-β = (s-1)*β := by
    have he : s-1+1 = s := by omega
    have hf : s*β = (s-1)*β + β := by
      calc
        s*β = (s-1+1)*β := congrArg (fun x => x*β) he.symm
        _ = (s-1)*β + β := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hu : (β-1) ∣ (Table1.word p s h seed app).length-β := by
    rw [hlen, hdiff]
    obtain ⟨k, hk⟩ := hsize
    refine ⟨k*β, ?_⟩
    rw [hk, Nat.mul_assoc]
  have hi : (β-1) ∣ ((Table1.word p s h seed app).drop β).length := by
    simpa using hu
  exact fifo_length_multiple_run β _ hβ huβ hu hi run

/-- Any old atom at the firing frontier covers the next-phase spill; this
includes neutral and epsilon objects and does not assume a projected bit. -/
theorem Table1.nonempty_old_covers_spill (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (rest : List Table1.Atom) (hp : 0 < p)
    (hs : 21*p ≤ s) (hne : rest ≠ []) :
    phase p ((h+1)%p) ≤ (Table1.atomQueue (Table1.word p s h seed app) rest).length := by
  cases rest with
  | nil => contradiction
  | cons a rest =>
    have h := Table1.atom_length p s h ((h+1)%p) seed app a hp (by omega)
    simp only [Table1.atomQueue, List.flatMap_cons, List.length_append]
    omega

/-- Thus the corrected two-b marker is retained after crossing whenever an
old atom remains, even if the projected source tail is empty. -/
theorem Table1.nonempty_old_marker_preserved (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (rest : List Table1.Atom) (hp : 0 < p)
    (hs : 21*p ≤ s) (hne : rest ≠ []) :
    (Table1.atomQueue (Table1.word p s h seed app) rest ++
      ([Sym.b,Sym.b] ++ (List.replicate (s-2) (Table1.word p s h seed app)).flatten)).drop
        (phase p ((h+1)%p)) =
    (Table1.atomQueue (Table1.word p s h seed app) rest).drop (phase p ((h+1)%p)) ++
      [Sym.b,Sym.b] ++ (List.replicate (s-2) (Table1.word p s h seed app)).flatten := by
  exact Table1.exceptional_marker_preserved _ _ _ _
    (Table1.nonempty_old_covers_spill p s h seed app rest hp hs hne)

/-- A nonempty source tail forces a nonempty old physical atom suffix. -/
theorem Table1.nonempty_bits_old (rest : List Table1.Atom)
    (hbits : Table1.atomBits rest ≠ []) : rest ≠ [] := by
  intro he
  subst rest
  exact hbits rfl

/-- At an empty old suffix, sufficiently large spill consumes both markers;
this is a local edge case, not a claim of reachability from startup. -/
theorem Table1.empty_old_marker_swallowed (u : List Sym) (s spill : Nat)
    (h : 2 ≤ spill) :
    ([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten).drop spill =
      ((List.replicate (s-2) u).flatten).drop (spill-2) := by
  cases spill with
  | zero => omega
  | succ spill =>
    cases spill with
    | zero => omega
    | succ spill => simp

/-- A raw run with nonempty productions has nonempty endpoints after a step. -/
theorem fifo_run_nonempty (β : Nat) (u : List Sym) (hu : u ≠ [])
    {n : Nat} {w v : List Sym} (hw : w ≠ [])
    (run : fifoRun β (binaryProduction u) n w v) : v ≠ [] := by
  induction run with
  | zero => exact hw
  | @cons n w mid v st tail ih =>
    apply ih
    obtain ⟨a, r, eq, hl, hv⟩ := st
    rw [hv]
    cases a <;> simp [binaryProduction, hu]

/-- Once a reachable all-b queue is obtained, the page 15 congruence is
already established even if the preceding physical steps crossed boundaries. -/
theorem Table1.reachable_all_b_drains_exact (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hs : 2 ≤ s)
    (hsize : (20*p-1) ∣ s-1) (n steps : Nat)
    (run : fifoRun (20*p) (binaryProduction (Table1.word p s h seed app)) steps
      ((Table1.word p s h seed app).drop (20*p)) (List.replicate n .b)) :
    ∃ k, fifoRun (20*p) (binaryProduction (Table1.word p s h seed app)) k
      (List.replicate n .b) (List.replicate (20*p-1) .b) := by
  have hβ : 2 ≤ 20*p := by omega
  have hinit : ((Table1.word p s h seed app).drop (20*p)) ≠ [] := by
    have hl : 0 < ((Table1.word p s h seed app).drop (20*p)).length := by
      simp only [List.length_drop, Table1.word_length]
      have hl' := Nat.mul_le_mul_right (20*p) hs
      omega
    intro eq
    simp [eq] at hl
  have hu : Table1.word p s h seed app ≠ [] := by
    intro he
    have hl := Table1.word_length p s h seed app
    rw [he] at hl
    simp only [List.length_nil] at hl
    have hl' := Nat.mul_le_mul_right (20*p) hs
    omega
  have hn : 0 < n := by
    have hh := fifo_run_nonempty (20*p) _ hu hinit run
    cases n with
    | zero => simp at hh
    | succ n => omega
  have hd := Table1.raw_length_multiple p s h seed app hp (by omega) hsize run
  have hd' : (20*p-1) ∣ n := by simpa using hd
  exact all_b_terminates_exact (20*p) n _ hβ hn hd'

#print axioms Table1.nonempty_bits_old
#print axioms Table1.empty_old_marker_swallowed
#print axioms fifo_run_nonempty
#print axioms Table1.reachable_all_b_drains_exact
#print axioms Table1.nonempty_old_covers_spill
#print axioms Table1.nonempty_old_marker_preserved
#print axioms fifo_length_multiple_step
#print axioms fifo_length_multiple_run
#print axioms Table1.raw_length_multiple
end NearyPCP4
