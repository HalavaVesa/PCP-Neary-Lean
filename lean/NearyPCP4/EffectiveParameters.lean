import TileForwardBridge
import Pcp5Lean.PCP5FixedSourceComputable

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.EffectiveParameters
open NearyPCP4 NearyPCP4.Table1 NearyPCP4.ResidualBridge
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1
open Pcp5Lean.Simulation.RepairedCompilerCorrect


/-- Sum over one full period, including every actual row. -/
def appBound (P : CyclicProgram) : Nat :=
  ∑ i ∈ Finset.range P.period, (app P i).length

theorem app_le_bound (P : CyclicProgram) (i : Nat) : (app P i).length ≤ appBound P := by
  have hi : i % P.period ∈ Finset.range P.period := Finset.mem_range.mpr (Nat.mod_lt _ P.positive)
  have he : app P (i % P.period) = app P i := by simp [app]
  rw [← he]
  exact (Finset.single_le_sum (f := fun j => (app P j).length) (fun _ _ => Nat.zero_le _) hi)

def program {m k : Nat} (H : Section2Halting.HaltingMachine m k) : CyclicProgram :=
  Pcp5Lean.Simulation.DoublingRepair.program
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)

def seed {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) : List Bool :=
  (Pcp5Lean.Simulation.RepairedReachableCuts.configOf H
    (.old (.stateFirst (Pcp5Lean.Simulation.StructuralPrefixInvariant.seedLayout H input)))).queue

def base (p n a : Nat) : Nat := 21*p + (21*n + 20*p + 1) + 21*a

def select (p n a : Nat) : Nat := (20*p-1) * (base p n a + 1) + 1

theorem select_specs (p n a : Nat) (hp : 0 < p) :
    21*p ≤ select p n a ∧ 21*n + 20*p + 1 ≤ select p n a + 4 ∧
    21*a ≤ select p n a ∧ (20*p-1) ∣ select p n a-1 := by
  have hpos : 1 ≤ 20*p-1 := by omega
  have hmul : base p n a + 1 ≤ (20*p-1) * (base p n a + 1) := by
    simpa using Nat.mul_le_mul_right (base p n a + 1) hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [select, base] at *; omega
  · simp only [select, base] at *; omega
  · simp only [select, base] at *; omega
  · simp only [select, Nat.add_sub_cancel_right]; exact Nat.dvd_mul_right _ _

def size {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) : Nat :=
  select (program H).period (seed H input).length (appBound (program H))

theorem size_specs {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) :
    21*(program H).period ≤ size H input ∧
    21*(seed H input).length + 20*(program H).period + 1 ≤ size H input+4 ∧
    (∀ i, 21*(app (program H) i).length ≤ size H input) ∧
    (20*(program H).period-1) ∣ size H input-1 := by
  have h := select_specs (program H).period (seed H input).length (appBound (program H)) (program H).positive
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  intro i
  exact le_trans (Nat.mul_le_mul_left 21 (app_le_bound _ i)) h.2.2.1

def halt {m k : Nat} (H : Section2Halting.HaltingMachine m k) : Fin (program H).period :=
  Pcp5Lean.Simulation.DoublingRepair.halt
    (Pcp5Lean.Simulation.StructuralFifo.N m k) (Pcp5Lean.Simulation.StructuralFifo.rulesOf H)

def production {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) : List Sym :=
  word (program H).period (size H input) (halt H).val (seed H input) (app (program H))

def middle {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) : List Sym :=
  ((production H input).drop 1).dropLast

theorem production_endpoints {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) :
    production H input = Sym.c :: middle H input ++ [Sym.b] := by
  have spec := size_specs H input
  obtain ⟨mid, eq, _⟩ := TileInduction.table_word_endpoints (program H).period (size H input)
    (halt H).val (seed H input) (app (program H)) (program H).positive spec.1
    (seed_and_halt_bounds H input).2.1 spec.2.1
  have eq' : production H input = Sym.c :: mid ++ [Sym.b] := eq
  have hm : middle H input = mid := by simp [middle, eq']
  simpa [hm] using eq'

theorem effective_iff {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) :
    (∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) ↔
    ∃ xs, solution (20*(program H).period) (middle H input) xs := by
  have spec := size_specs H input
  have iff := TileForwardBridge.repaired_source_halts_iff_match H input (size H input)
    spec.1 spec.2.1 spec.2.2.1 spec.2.2.2
  change (∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) ↔
    ∃ mid, production H input = Sym.c :: mid ++ [Sym.b] ∧
      ∃ xs, solution (20*(program H).period) mid xs at iff
  constructor
  · intro h
    obtain ⟨mid, eq, xs, sol⟩ := iff.mp h
    have hm : middle H input = mid := by simp [middle, eq]
    exact ⟨xs, by simpa [hm] using sol⟩
  · intro h
    exact iff.mpr ⟨middle H input, production_endpoints H input, h⟩

/-- Four indexed pairs, with repetitions retained. -/
def pairs {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) : List (Word × Word) :=
  List.ofFn (tiles (20*(program H).period) (middle H input))

theorem pairs_length {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) :
    (pairs H input).length = 4 := by simp [pairs]

def indexedSolution (ps : List (Word × Word)) (xs : List (Fin ps.length)) : Prop :=
  xs ≠ [] ∧ xs.flatMap (fun i => (ps.get i).1) = xs.flatMap (fun i => (ps.get i).2)

theorem indexed_iff {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) :
    (∃ xs, indexedSolution (pairs H input) xs) ↔
    ∃ xs, solution (20*(program H).period) (middle H input) xs := by
  unfold pairs indexedSolution solution top bot
  simp only [List.get_ofFn]
  change (∃ xs : List (Fin 4), xs ≠ [] ∧
    xs.flatMap (fun i => (tiles (20*(program H).period) (middle H input) i).1) =
      xs.flatMap (fun i => (tiles (20*(program H).period) (middle H input) i).2) ) ↔ _
  rfl

theorem source_iff_indexed {m k : Nat} (H : Section2Halting.HaltingMachine m k) (input : List (Fin (k+1))) :
    (∃ n d, Section2TerminalReachability.sourceRun H n
      (Section2Initialization.ordinaryStart H.machine input) = some d ∧
      Section2Halting.sourceNext H d = none) ↔
    ∃ xs, indexedSolution (pairs H input) xs :=
  (effective_iff H input).trans (indexed_iff H input).symm

#print axioms app_le_bound
#print axioms size_specs
#print axioms effective_iff
#print axioms source_iff_indexed
end NearyPCP4.EffectiveParameters
