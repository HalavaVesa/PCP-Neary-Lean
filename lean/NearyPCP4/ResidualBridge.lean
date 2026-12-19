import NearyPCP4.ResidualTraversal
import Alpha0Bridge
import Pcp5Lean.EndToEnd

/-! Offline bridge: the actual PCP5 cyclic source, not its physical compiler. -/
namespace NearyPCP4.ResidualBridge
open NearyPCP4.Table1 Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1
open Pcp5Lean.Simulation.RepairedCompilerCorrect

def app (P : CyclicProgram) (i : Nat) : List Bool :=
  P.appendant ⟨i % P.period, Nat.mod_lt _ P.positive⟩

theorem app_at (P : CyclicProgram) (i : Fin P.period) : app P i.val = P.appendant i := by
  simp [app, Nat.mod_eq_of_lt i.isLt]

/-- Exact period, phase, queue and appendant adapter, forward direction. -/
theorem source_to_pcp (P : CyclicProgram) {n m q : Nat} {xs ys : List Bool}
    (hm : m < P.period) (r : SourceRun P.period (app P) n m xs q ys) :
    ∃ hq : q < P.period, CyclicRun P n ⟨⟨m, hm⟩, xs⟩ ⟨⟨q, hq⟩, ys⟩ := by
  induction r with
  | zero => exact ⟨hm, CyclicRun.zero _⟩
  | @cons n m q ys b tail run ih =>
    have hm' : (m+1)%P.period < P.period := Nat.mod_lt _ P.positive
    obtain ⟨hq, rr⟩ := ih hm'
    refine ⟨hq, CyclicRun.cons ?_ rr⟩
    simpa [app, Nat.mod_eq_of_lt hm, advancePC] using
      (CyclicStep.read (P := P) ⟨m, hm⟩ b tail)

/-- Every reference run translates back, without introducing an extra step. -/
theorem pcp_to_source (P : CyclicProgram) {n : Nat} {a b : CyclicConfig P}
    (r : CyclicRun P n a b) :
    SourceRun P.period (app P) n a.pc.val a.queue b.pc.val b.queue := by
  induction r with
  | zero => exact SourceRun.zero _ _
  | @cons n a d e st run ih =>
    cases st with
    | read i bit tail =>
      have ih' : SourceRun P.period (app P) n ((i.val+1)%P.period)
          (tail ++ (if bit then app P i.val else [])) e.pc.val e.queue := by
        simpa [app_at, advancePC] using ih
      exact SourceRun.cons bit tail ih'

theorem quiet_to_safe (P : CyclicProgram) (h : Fin P.period)
    {n m : Nat} {xs ys : List Bool} (hm : m < P.period)
    (r : CyclicQuietRun P.period h.val (app P) n m xs h.val ys) :
    SafeRun P h n ⟨⟨m, hm⟩, xs⟩ ⟨h, ys⟩ := by
  have sr := quiet_to_source _ _ _ r
  obtain ⟨hq, hr⟩ := source_to_pcp P hm sr
  have endeq : (⟨h.val, hq⟩ : Fin P.period) = h := Fin.ext rfl
  rw [endeq] at hr
  apply safe_of_prefix P h hr
  intro k hk c pref fire
  have no := quiet_source_no_earlier _ _ _ r k hk c.pc.val c.queue (pcp_to_source P pref)
  apply no
  exact ⟨congrArg Fin.val fire.1, fire.2⟩

/-- The actual repaired source: all strict prefixes while the old bit residual
is consumed are nonfiring for *any* replacement suffix. The endpoint itself
is intentionally not asserted safe. -/
theorem repaired_first_residual_any_suffix {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1)))
    (t : Nat) (r replacement : List Bool)
    (first : CyclicQuietRun
      (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period
      (Pcp5Lean.Simulation.DoublingRepair.halt
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).val
      (app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)))
      t 0 (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
      (Pcp5Lean.Simulation.DoublingRepair.halt
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).val (true :: r)) :
    let P := Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let h := Pcp5Lean.Simulation.DoublingRepair.halt
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    (∀ j, j < r.length → ∀ q xs,
      SourceRun P.period (app P) j (advancePC P h).val (r ++ replacement) q xs →
      ¬ (q = h.val ∧ ∃ tail, xs = true :: tail)) ∧
    ∃ q xs, SourceRun P.period (app P) r.length
      (advancePC P h).val (r ++ replacement) q xs ∧
      ∃ added, xs = replacement ++ added := by
  dsimp only
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let seed := Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))
  have seedpc : seed.pc.val = 0 := (seed_and_halt_bounds H input).1
  have eqpc : seed.pc = (⟨0, P.positive⟩ : Fin P.period) := Fin.ext seedpc
  have seedid : seed = ⟨⟨0, P.positive⟩, seed.queue⟩ := by
    cases es : seed with
    | mk pc queue =>
      rw [es] at eqpc
      change pc = ⟨0, P.positive⟩ at eqpc
      subst pc
      rfl
  have safe : SafeRun P h t seed ⟨h, true :: r⟩ := by
    rw [seedid]
    exact quiet_to_safe P h P.positive first
  have orig := (every_first_firing_residual H input t r safe).1
  have any := residual_safety_any_suffix P h (advancePC P h) r (P.appendant h) replacement orig
  constructor
  · intro j hj q xs run fire
    obtain ⟨hq, rr⟩ := source_to_pcp P (advancePC P h).isLt run
    apply any j hj _ rr
    exact ⟨Fin.ext fire.1, fire.2⟩
  · obtain ⟨d, run⟩ := cyclic_run_exists_through_prefix P
      ⟨advancePC P h, r ++ replacement⟩ r.length (by simp)
    obtain ⟨added, eq⟩ := residual_suffix_preserved P (advancePC P h) r replacement run (by omega)
    exact ⟨d.pc.val, d.queue, pcp_to_source P run, added, by simpa using eq⟩

/-- The restricted first-firing source theorem supplies strict safety for
any packet-shaped old residual with matching bit projection. -/
theorem repaired_packet_old_safe {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1)))
    (t : Nat) (r : List Bool) (qs : List Packet) (hbits : packetBits qs = r)
    (first : CyclicQuietRun
      (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period
      (Pcp5Lean.Simulation.DoublingRepair.halt
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).val
      (app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)))
      t 0 (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
      (Pcp5Lean.Simulation.DoublingRepair.halt
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).val (true :: r)) :
    let P := Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let h := Pcp5Lean.Simulation.DoublingRepair.halt
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    oldSafe P.period h.val (advancePC P h).val (packetQueue P.period qs) := by
  dsimp only
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  apply packet_source_safety_to_old P.period h.val (app P) P.positive qs
    (advancePC P h).val [] (advancePC P h).isLt
  intro replacement j hj q xs run
  have any := (repaired_first_residual_any_suffix H input t r replacement first).1
  apply any j (by simpa [hbits] using hj) q xs
  simpa [hbits] using run

/-- Physical execution of the actual repaired source through all old
encoded packets, with the exact corrected marker and FIFO suffix. -/
theorem repaired_first_traverses_old {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1)))
    (t s : Nat) (r : List Bool)
    (first : CyclicQuietRun
      (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period
      (Pcp5Lean.Simulation.DoublingRepair.halt
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).val
      (app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)))
      t 0 (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
      (Pcp5Lean.Simulation.DoublingRepair.halt
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).val (true :: r))
    (hs : 21*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period ≤ s)
    (hsize : 21*(Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue.length +
      20*(Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period + 1 ≤ s+4)
    (hbound : ∀ i, 21*((app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H))) i).length ≤ s)
    (hzero : (app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H))) 0 ≠ []) :
    let P := Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let h := Pcp5Lean.Simulation.DoublingRepair.halt
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
      (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
    let u := word P.period s h.val seed (app P)
    ∃ steps q out, fifoRun (20*P.period) (binaryProduction u) steps (u.drop (20*P.period))
      ((([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten) ++ atomQueue u out).drop (phase P.period q)) ∧
      q < P.period := by
  dsimp only
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
  have bounds := seed_and_halt_bounds H input
  have safe : ∀ replacement, SourceNoEarlier P.period h.val (app P) r.length
      ((h.val+1)%P.period) (r ++ replacement) := by
    intro replacement j hj q xs run
    have any := (repaired_first_residual_any_suffix H input t r replacement first).1
    exact any j hj q xs (by simpa [advancePC] using run)
  exact source_firing_traverses_old P.period s h.val t seed r (app P) P.positive
    bounds.2.2.1 h.isLt hs bounds.2.1 hsize hbound hzero first safe

/-- For the actual restricted source, first firing and raw physical halting
are equivalent under the explicit Table 1 size and source interface bounds. -/
theorem repaired_firing_iff_raw_halt {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) (s : Nat)
    (hs : 21*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period ≤ s)
    (hsize : 21*(Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue.length +
      20*(Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period + 1 ≤ s+4)
    (hbound : ∀ i, 21*((app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H))) i).length ≤ s)
    (hzero : (app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H))) 0 ≠ []) :
    let P := Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let h := Pcp5Lean.Simulation.DoublingRepair.halt
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
      (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
    let u := word P.period s h.val seed (app P)
    (∃ t r, CyclicQuietRun P.period h.val (app P) t 0 seed h.val (true :: r)) ↔
    (∃ n v, fifoRun (20*P.period) (binaryProduction u) n (u.drop (20*P.period)) v ∧ v.length < 20*P.period) := by
  dsimp only
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
  have bounds := seed_and_halt_bounds H input
  constructor
  · rintro ⟨t, r, first⟩
    have safe : ∀ replacement, SourceNoEarlier P.period h.val (app P) r.length
        ((h.val+1)%P.period) (r ++ replacement) := by
      intro replacement j hj q xs run
      have any := (repaired_first_residual_any_suffix H input t r replacement first).1
      exact any j hj q xs (by simpa [advancePC] using run)
    exact source_firing_implies_raw_halt P.period s h.val t seed r (app P) P.positive
      bounds.2.2.1 h.isLt hs bounds.2.1 hsize hbound hzero first safe
  · rintro ⟨n, v, run, short⟩
    obtain ⟨t, r, source, quiet⟩ := raw_halt_implies_source_firing P.period s h.val seed
      (app P) P.positive h.isLt hs bounds.2.1 hsize hbound hzero n v run short
    exact ⟨t, r, source_no_earlier_to_quiet _ _ _ source quiet⟩

theorem repaired_firing_iff_exact_drain {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) (s : Nat)
    (hs : 21*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period ≤ s)
    (hsize : 21*(Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue.length +
      20*(Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period + 1 ≤ s+4)
    (hbound : ∀ i, 21*((app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H))) i).length ≤ s)
    (hzero : (app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H))) 0 ≠ [])
    (hcong : (20*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period-1) ∣ s-1) :
    let P := Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let h := Pcp5Lean.Simulation.DoublingRepair.halt
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
      (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
    let u := word P.period s h.val seed (app P)
    (∃ t r, CyclicQuietRun P.period h.val (app P) t 0 seed h.val (true :: r)) ↔
    (∃ n, fifoRun (20*P.period) (binaryProduction u) n (u.drop (20*P.period))
      (List.replicate (20*P.period-1) .b)) := by
  dsimp only
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
  have bounds := seed_and_halt_bounds H input
  constructor
  · rintro ⟨t, r, first⟩
    have safe : ∀ replacement, SourceNoEarlier P.period h.val (app P) r.length
        ((h.val+1)%P.period) (r ++ replacement) := by
      intro replacement j hj q xs run
      have any := (repaired_first_residual_any_suffix H input t r replacement first).1
      exact any j hj q xs (by simpa [advancePC] using run)
    exact source_firing_drains_exact P.period s h.val t seed r (app P) P.positive
      bounds.2.2.1 h.isLt hs bounds.2.1 hsize hbound hzero hcong first safe
  · rintro ⟨n, run⟩
    apply (repaired_firing_iff_raw_halt H input s hs hsize hbound hzero).2
    exact ⟨n, _, run, by simp; have := P.positive; omega⟩

/-- Actual repaired PCP5 program satisfies the table's PC-zero nonempty
appendant condition; no empty-row replacement is assumed. -/
theorem repaired_app_zero_nonempty {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) :
    app (Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)) 0 ≠ [] := by
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  have a := NearyPCP4.Alpha0Bridge.repaired_zero_nonempty
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  simpa [app, P] using a

/-- The restricted machine halts iff the actual Table 1 tag system reaches
its exact all-b terminal queue, under the explicit effective size bounds. -/
theorem repaired_source_halts_iff_exact_drain {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) (s : Nat)
    (hs : 21*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period ≤ s)
    (hsize : 21*(Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue.length +
      20*(Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period + 1 ≤ s+4)
    (hbound : ∀ i, 21*((app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H))) i).length ≤ s)
    (hcong : (20*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period-1) ∣ s-1) :
    let P := Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let h := Pcp5Lean.Simulation.DoublingRepair.halt
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
      (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
    let u := word P.period s h.val seed (app P)
    (∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) ↔
    (∃ n, fifoRun (20*P.period) (binaryProduction u) n (u.drop (20*P.period))
      (List.replicate (20*P.period-1) .b)) := by
  dsimp only
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let seed := Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))
  have seedid : seed = ⟨⟨0, P.positive⟩, seed.queue⟩ := by
    have epc : seed.pc = (⟨0, P.positive⟩ : Fin P.period) := Fin.ext (seed_and_halt_bounds H input).1
    cases es : seed with
    | mk pc queue =>
      rw [es] at epc
      change pc = ⟨0, P.positive⟩ at epc
      subst pc
      rfl
  have firing := repaired_firing_iff_exact_drain H input s hs hsize hbound
    (repaired_app_zero_nonempty H) hcong
  constructor
  · intro stop
    obtain ⟨t, d, run, fire⟩ := Pcp5Lean.Simulation.RepairedHalting.source_halt_fires H input stop
    obtain ⟨epc, tail, eq⟩ := fire
    have ed : d = ⟨h, true :: tail⟩ := by
      cases d with
      | mk pc queue =>
        change pc = h at epc
        change queue = true :: tail at eq
        subst pc
        subst queue
        rfl
    change SafeRun P h t seed d at run
    rw [seedid, ed] at run
    have sr := pcp_to_source P (safe_to_run P h run)
    have safe : SourceNoEarlier P.period h.val (app P) t 0 seed.queue := by
      intro j hj q xs rr hf
      obtain ⟨hq, pr⟩ := source_to_pcp P P.positive rr
      have no := safe_prefix_no_firing P h run j hj ⟨⟨q,hq⟩,xs⟩ pr
      apply no
      exact ⟨Fin.ext hf.1, hf.2⟩
    exact firing.mp ⟨t, tail, source_no_earlier_to_quiet _ _ _ sr safe⟩
  · intro exactdrain
    obtain ⟨t, tail, quiet⟩ := firing.mpr exactdrain
    obtain ⟨hq, run⟩ := source_to_pcp P P.positive (quiet_to_source _ _ _ quiet)
    have he : (⟨h.val,hq⟩ : Fin P.period) = h := Fin.ext rfl
    rw [he, ← seedid] at run
    exact (Pcp5Lean.Simulation.RepairedPositiveEdges.source_halts_iff_actual_firing H input).2
      ⟨t, ⟨h,true :: tail⟩, run, ⟨rfl, tail, rfl⟩⟩

#print axioms repaired_source_halts_iff_exact_drain
#print axioms repaired_app_zero_nonempty
#print axioms repaired_firing_iff_exact_drain
#print axioms repaired_firing_iff_raw_halt
#print axioms repaired_first_traverses_old
#print axioms repaired_packet_old_safe
#print axioms repaired_first_residual_any_suffix
#print axioms app_at
#print axioms source_to_pcp
#print axioms pcp_to_source
#print axioms quiet_to_safe
end NearyPCP4.ResidualBridge
