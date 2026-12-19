import NearyPCP4.ParityIntegration
import ResidualBridge

/-! Boundary invariant for the actual repaired PCP5 cyclic source. -/
namespace NearyPCP4.ParityBridge
open NearyPCP4 NearyPCP4.Table1 NearyPCP4.ResidualBridge
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1
open Pcp5Lean.Simulation.RepairedCompilerCorrect

/-- Every nonterminal physical state of the actual corrected table has b at
its deletion boundary. No parity, scheduler, or firing premise is assumed. -/
theorem repaired_reachable_boundary {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) (s : Nat)
    (hs : 21*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period ≤ s)
    (hsize : 21*(Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue.length +
      20*(Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period + 1 ≤ s+4)
    (hbound : ∀ i, 21*((app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H))) i).length ≤ s)
    (n : Nat) {w : List Sym}
    (run :
      let P := Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
      let h := Pcp5Lean.Simulation.DoublingRepair.halt
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
      let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
      let u := word P.period s h.val seed (app P)
      fifoRun (20*P.period) (binaryProduction u) n (u.drop (20*P.period)) w)
    (len : 20*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period ≤ w.length) :
    w[20*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period-1]? = some .b := by
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
  have bounds := seed_and_halt_bounds H input
  have safe : ∀ t r, CyclicQuietRun P.period h.val (app P) t 0 seed h.val (true :: r) →
      ∀ replacement, SourceNoEarlier P.period h.val (app P) r.length ((h.val+1)%P.period)
        (r ++ replacement) := by
    intro t r first replacement j hj q xs rr
    have any := (repaired_first_residual_any_suffix H input t r replacement first).1
    exact any j hj q xs (by simpa [advancePC] using rr)
  exact reachable_boundary_of_first_safety P.period s h.val seed (app P) P.positive
    bounds.2.2.1 h.isLt hs bounds.2.1 hsize hbound (repaired_app_zero_nonempty H) safe n run len


/-- Every nonterminal c-read of the actual corrected table has even queue length. No parity, scheduler, or firing premise is assumed. -/
theorem repaired_reachable_c_even {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) (s : Nat)
    (hs : 21*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period ≤ s)
    (hsize : 21*(Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue.length +
      20*(Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period + 1 ≤ s+4)
    (hbound : ∀ i, 21*((app (Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H))) i).length ≤ s)
    (n : Nat) {w : List Sym}
    (run :
      let P := Pcp5Lean.Simulation.DoublingRepair.program
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
      let h := Pcp5Lean.Simulation.DoublingRepair.halt
        (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
      let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
        (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
      let u := word P.period s h.val seed (app P)
      fifoRun (20*P.period) (binaryProduction u) n (u.drop (20*P.period)) w)
    (len : 20*(Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period ≤ w.length)
    (head : w.head? = some .c) : w.length % 2 = 0 := by
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
  have bounds := seed_and_halt_bounds H input
  have safe : ∀ t r, CyclicQuietRun P.period h.val (app P) t 0 seed h.val (true :: r) →
      ∀ replacement, SourceNoEarlier P.period h.val (app P) r.length ((h.val+1)%P.period)
        (r ++ replacement) := by
    intro t r first replacement j hj q xs rr
    have any := (repaired_first_residual_any_suffix H input t r replacement first).1
    exact any j hj q xs (by simpa [advancePC] using rr)
  exact reachable_c_even_of_first_safety P.period s h.val seed (app P) P.positive
    bounds.2.2.1 h.isLt hs bounds.2.1 hsize hbound (repaired_app_zero_nonempty H) safe n run len head

#print axioms repaired_reachable_boundary
#print axioms repaired_reachable_c_even
end NearyPCP4.ParityBridge
