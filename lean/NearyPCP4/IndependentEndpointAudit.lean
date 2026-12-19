import EffectiveComputability

/-! Independent structural strengthening of the literal indexed endpoint. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.IndependentEndpointAudit
open NearyPCP4 NearyPCP4.EffectiveParameters NearyPCP4.EffectiveComputability

/-- This is false at β = 0: the third and fourth pairs coincide. -/
theorem literal_tiles_distinct (β : Nat) (middle : List Sym) (hβ : 0 < β) :
    (List.ofFn (tiles β middle)).Nodup := by
  simp only [List.ofFn_succ, List.ofFn_zero, tiles, code, List.not_mem_nil,
    not_false_eq_true, List.nodup_cons, List.nodup_nil, and_true, List.mem_cons]
  simp [show β ≠ 0 by omega]

theorem literal_tiles_nonempty (β : Nat) (middle : List Sym) :
    ∀ t ∈ List.ofFn (tiles β middle), t.1 ≠ [] ∧ t.2 ≠ [] := by
  simp [List.ofFn_succ, List.ofFn_zero, tiles, code]

theorem generated_distinct {m k : Nat} (H : Section2Halting.HaltingMachine m k)
    (input : List (Fin (k+1))) : (pairs H input).Nodup := by
  apply literal_tiles_distinct
  have := (program H).positive
  omega

theorem generated_nonempty {m k : Nat} (H : Section2Halting.HaltingMachine m k)
    (input : List (Fin (k+1))) : ∀ t ∈ pairs H input, t.1 ≠ [] ∧ t.2 ≠ [] :=
  literal_tiles_nonempty _ _

def DistinctNonemptySolvable (ps : List (Word × Word)) : Prop :=
  ps.length = 4 ∧ ps.Nodup ∧ (∀ t ∈ ps, t.1 ≠ [] ∧ t.2 ≠ []) ∧
    ∃ xs, indexedSolution ps xs

theorem source_iff_distinct_nonempty {m k : Nat} (H : Section2Halting.HaltingMachine m k)
    (input : List (Fin (k+1))) :
    Pcp5Lean.EndToEnd.sourceHalts H input ↔ DistinctNonemptySolvable (pairs H input) := by
  constructor
  · intro h
    exact ⟨pairs_length H input, generated_distinct H input, generated_nonempty H input,
      (source_iff_indexed H input).mp h⟩
  · intro h
    exact (source_iff_indexed H input).mpr h.2.2.2

theorem distinct_nonempty_reduction {α : Type*} [Primcodable α] {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : α → List (Fin (k+1)))
    (hi : Computable input) :
    (fun x => Pcp5Lean.EndToEnd.sourceHalts H (input x)) ≤₀ DistinctNonemptySolvable := by
  exact ⟨fun x => pairs H (input x), (fixed_pairs_computable H).comp hi,
    fun x => source_iff_distinct_nonempty H (input x)⟩

/-- The same fixed universal source reduces to the syntactically restricted
    predicate; no reduction from arbitrary four-position instances is assumed. -/
theorem distinct_nonempty_not_computable : ¬ ComputablePred DistinctNonemptySolvable := by
  intro h
  classical
  -- Use the same fixed universal source, not an arbitrary-instance filter.
  obtain ⟨c, hc⟩ := Pcp5Lean.PCP5Problem.exists_universal_supported_tm0
  letI : Inhabited Turing.PartrecToTM2.Λ' :=
    ⟨Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt⟩
  let M := Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
  obtain ⟨S, hs⟩ := Pcp5Lean.PCP5Problem.universal_tm0_finite_support c
  letI : Inhabited {q // q ∈ S} := Pcp5Lean.PCP5Problem.SupportedTM0.supportInhabited M S hs
  let M' := Pcp5Lean.PCP5Problem.SupportedTM0.finiteMachine M S hs
  obtain ⟨m, k, H, input, hi, he⟩ := Pcp5Lean.PCP5Problem.finite_tm0_to_source M'
  let init : Nat.Partrec.Code → List Pcp5Lean.PCP5Problem.UniversalAlphabet := fun x =>
    Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [Encodable.encode x])
  have input_comp : Computable (fun x => input (init x)) :=
    (hi.comp Pcp5Lean.PCP5Problem.universal_tm0_input_primrec).to_comp
  have source_dec := ComputablePred.computable_of_manyOneReducible
    (distinct_nonempty_reduction H (fun x => input (init x)) input_comp) h
  have halt_dec : ComputablePred (fun x : Nat.Partrec.Code => (Nat.Partrec.Code.eval x 0).Dom) := by
    apply source_dec.of_eq
    intro x
    have h₁ := hc x
    have h₂ := Pcp5Lean.PCP5Problem.SupportedTM0.finiteMachine_eval_dom M S hs (init x)
    have h₃ := he (init x)
    exact h₃.trans (h₂.trans h₁)
  exact ComputablePred.halting_problem 0 halt_dec

def EncodedDistinctNonemptySolvable (n : Nat) : Prop :=
  DistinctNonemptySolvable (Pcp5Lean.PCP5Problem.decodeInstance n)

theorem encoded_distinct_nonempty_not_computable :
    ¬ ComputablePred EncodedDistinctNonemptySolvable := by
  intro h
  apply distinct_nonempty_not_computable
  apply ComputablePred.computable_of_manyOneReducible
    (⟨Pcp5Lean.PCP5Problem.encodeInstance, Pcp5Lean.PCP5Problem.encode_instance_computable, ?_⟩ :
      DistinctNonemptySolvable ≤₀ EncodedDistinctNonemptySolvable) h
  intro ps
  simp [EncodedDistinctNonemptySolvable]

#print axioms encoded_distinct_nonempty_not_computable
#print axioms literal_tiles_distinct
#print axioms generated_nonempty
#print axioms source_iff_distinct_nonempty
#print axioms distinct_nonempty_reduction
#print axioms distinct_nonempty_not_computable
end NearyPCP4.IndependentEndpointAudit
