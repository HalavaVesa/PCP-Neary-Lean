import NearyPCP4.TileInduction
import NearyPCP4.TileDecoding
import ParityBridge

/-! Actual repaired-source halting implies a match of the literal four tiles.
This bridge is checked in the scratch copy of the local PCP5 reference. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.TileForwardBridge
open NearyPCP4 NearyPCP4.Table1 NearyPCP4.ResidualBridge
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1
open Pcp5Lean.Simulation.RepairedCompilerCorrect

/-- Forward simulation for the actual repaired machine, with the same size,
appendant and congruence hypotheses as the exact-drain bridge. -/
theorem repaired_source_halts_implies_match {m k : Nat}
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
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period-1) ∣ s-1)
    (halt : ∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) :
    let P := Pcp5Lean.Simulation.DoublingRepair.program
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let h := Pcp5Lean.Simulation.DoublingRepair.halt
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
    let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
      (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
    let u := word P.period s h.val seed (app P)
    ∃ middle, u = Sym.c :: middle ++ [Sym.b] ∧
      ∃ is, solution (20*P.period) middle is := by
  dsimp only
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
  let u := word P.period s h.val seed (app P)
  have seedne : seed ≠ [] := (seed_and_halt_bounds H input).2.1
  obtain ⟨middle, eq, b0⟩ := TileInduction.table_word_endpoints P.period s h.val seed (app P)
    P.positive hs seedne hsize
  refine ⟨middle, eq, ?_⟩
  obtain ⟨n, run⟩ := (repaired_source_halts_iff_exact_drain H input s hs hsize hbound hcong).mp halt
  have bb : ∀ j z, fifoRun (20*P.period) (binaryProduction u) j (u.drop (20*P.period)) z →
      20*P.period ≤ z.length → z[20*P.period-1]? = some .b := by
    intro j z r hz
    exact ParityBridge.repaired_reachable_boundary H input s hs hsize hbound j r hz
  have len : 20*P.period + 1 ≤ u.length := by
    rw [show u = word P.period s h.val seed (app P) from rfl, word_length]
    have pos := P.positive
    have hs' : 21*P.period ≤ s := hs
    have mul : 2*(20*P.period) ≤ s*(20*P.period) := Nat.mul_le_mul_right _ (by omega)
    omega
  have equ : u = Sym.c :: middle ++ [Sym.b] := eq
  rw [equ] at bb len
  rw [eq] at run b0
  exact TileInduction.exact_drain_solution (20*P.period) middle (by have := P.positive; omega)
    len b0 n run bb

/-- The actual repaired source halts iff its literal four-tile instance has an ordinary match. -/
theorem repaired_source_halts_iff_match {m k : Nat}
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
      (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)).period-1) ∣ s-1)
 :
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
    ∃ middle, u = Sym.c :: middle ++ [Sym.b] ∧
      ∃ is, solution (20*P.period) middle is := by
  dsimp only
  let P := Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let h := Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)
  let seed := (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue
  let u := word P.period s h.val seed (app P)
  constructor
  · exact repaired_source_halts_implies_match H input s hs hsize hbound hcong
  · rintro ⟨middle, eq, xs, sol⟩
    have len : 20*P.period ≤ u.length := by
      rw [show u = word P.period s h.val seed (app P) from rfl, word_length]
      have pos := P.positive
      have hsP : 21*P.period ≤ s := hs
      have mul : 20*P.period ≤ s*(20*P.period) := by
        simpa using Nat.mul_le_mul_right (20*P.period) (by omega : 1 ≤ s)
      omega
    have hlen : 20*P.period ≤ (Sym.c :: middle ++ [Sym.b]).length := by rw [← eq]; exact len
    obtain ⟨n, v, run, short⟩ := TileDecoding.ordinary_match_halts (20*P.period) middle xs
      (by have := P.positive; omega) hlen sol
    have fifo := TileDecoding.reaches_fifoRun (20*P.period) middle n _ _ run
    change fifoRun (20*P.period) (binaryProduction (Sym.c :: middle ++ [Sym.b])) n
      ((Sym.c :: middle ++ [Sym.b]).drop (20*P.period)) v at fifo
    rw [← eq] at fifo
    have fire := (repaired_firing_iff_raw_halt H input s hs hsize hbound
      (repaired_app_zero_nonempty H)).2 ⟨n, v, fifo, short⟩
    have drain := (repaired_firing_iff_exact_drain H input s hs hsize hbound
      (repaired_app_zero_nonempty H) hcong).1 fire
    exact (repaired_source_halts_iff_exact_drain H input s hs hsize hbound hcong).2 drain

#print axioms repaired_source_halts_iff_match

#print axioms repaired_source_halts_implies_match
end NearyPCP4.TileForwardBridge
