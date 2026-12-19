import Pcp5Lean.EndToEnd

/-! Bridge to the actual repaired PCP5 source, not its seed and not its 10p compiler. -/
namespace NearyPCP4.Alpha0Bridge
open Pcp5Lean.Simulation Pcp5Lean.Simulation.Stage1 Pcp5Lean.Simulation.Stage3

theorem repaired_zero_is_tape (n : Nat) (rules : Rules) :
    (Pcp5Lean.Simulation.DoublingRepair.program n rules).appendant
      ⟨0, (Pcp5Lean.Simulation.DoublingRepair.program n rules).positive⟩ = tape n 5 := by
  simp [Pcp5Lean.Simulation.DoublingRepair.program,
    Pcp5Lean.Simulation.Stage32.program, Pcp5Lean.Simulation.Stage32.lower4,
    Pcp5Lean.Simulation.Stage3.lower3, Pcp5Lean.Simulation.Stage2.lower2,
    Pcp5Lean.Simulation.Stage1.lower, z, nwZ]

theorem tape_five_length (n : Nat) : (tape n 5).length = p n := by
  exact spike_length 5 (p n) (by dsimp [p, z, nwZ]; omega)

theorem repaired_zero_nonempty (n : Nat) (rules : Rules) :
    (Pcp5Lean.Simulation.DoublingRepair.program n rules).appendant
      ⟨0, (Pcp5Lean.Simulation.DoublingRepair.program n rules).positive⟩ ≠ [] := by
  rw [repaired_zero_is_tape]
  intro he
  have hl := tape_five_length n
  rw [he] at hl
  simp only [List.length_nil] at hl
  dsimp [p, z, nwZ] at hl
  omega

theorem endToEnd_zero_nonempty {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) :
    (Pcp5Lean.EndToEnd.program H).appendant
      ⟨0, (Pcp5Lean.EndToEnd.program H).positive⟩ ≠ [] := by
  exact repaired_zero_nonempty _ _

#print axioms repaired_zero_is_tape
#print axioms tape_five_length
#print axioms repaired_zero_nonempty
#print axioms endToEnd_zero_nonempty
end NearyPCP4.Alpha0Bridge
