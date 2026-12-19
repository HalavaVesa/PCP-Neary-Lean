import EffectiveParameters
import Pcp5Lean.PCP5Unconditional

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.EffectiveComputability
open NearyPCP4 NearyPCP4.EffectiveParameters NearyPCP4.Table1
open Pcp5Lean.PCP5Problem
open Pcp5Lean.Simulation

private def symEquiv : Sym ≃ Bool where
  toFun | .b => false | .c => true
  invFun | false => .b | true => .c
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Primcodable Sym := Primcodable.ofEquiv Bool symEquiv
private instance : Finite Sym := Finite.of_injective symEquiv symEquiv.injective

/-- Modulo adapter for the actual bridge, not the zero-outside-period adapter. -/
theorem fixed_app_primrec (P : CyclicProgram) : Primrec (NearyPCP4.ResidualBridge.app P) := by
  have h := (Pcp5Lean.PCP5Problem.fixed_app_primrec P).comp
    (Primrec.nat_mod.comp Primrec.id (Primrec.const P.period))
  apply h.of_eq
  intro n
  simp [Pcp5Lean.EndToEnd.app, NearyPCP4.ResidualBridge.app, Nat.mod_lt _ P.positive]

theorem fixed_size_primrec {m k : Nat} (H : Section2Halting.HaltingMachine m k) :
    Primrec (size H) := by
  let α := List (Fin (k+1))
  have len : Primrec (fun x : α => (seed H x).length) := by
    exact Primrec.list_length.comp (cyclic_seed_queue_primrec H)
  have n : Primrec (fun x : α => 21 * (seed H x).length) :=
    Primrec.nat_mul.comp (Primrec.const 21) len
  have b : Primrec (fun x : α => base (program H).period (seed H x).length (appBound (program H))) := by
    unfold base
    exact Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_add.comp
        (Primrec.nat_add.comp n (Primrec.const _)) (Primrec.const 1))) (Primrec.const _)
  have t := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const (20*(program H).period-1))
      (Primrec.nat_add.comp b (Primrec.const 1))) (Primrec.const 1)
  exact t

theorem shortWord_primrec : Primrec NearyPCP4.Table1.shortWord := by
  have f : Primrec NearyPCP4.Table1.short := Primrec.dom_bool _
  exact Primrec.list_flatMap Primrec.id (f.comp Primrec.snd).to₂

theorem replicate_sym_primrec (b : Sym) : Primrec (fun n => List.replicate n b) := by
  have h : Primrec (fun n : Nat => (List.range n).map (fun _ => b)) :=
    Primrec.list_map Primrec.list_range (Primrec.const b)
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, List.replicate_succ']

theorem inputRow_primrec (p : Nat) : Primrec (fun x : Nat × List Bool => Table1.inputRow (20*p) x.1 x.2) := by
  let α := Nat × List Bool
  have v : Primrec (fun x : α => shortWord x.2) := shortWord_primrec.comp Primrec.snd
  have dropLast : Primrec (fun x : α => (shortWord x.2).dropLast) := by
    have t := Primrec.list_take.comp
      (Primrec.nat_sub.comp (Primrec.list_length.comp v) (Primrec.const 1)) v
    exact t.of_eq (fun _ => List.dropLast_eq_take.symm)
  have cnt : Primrec (fun x : α => x.1 + 4 - (21*x.2.length + 20*p)) :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 21)
        (Primrec.list_length.comp Primrec.snd)) (Primrec.const _))
  exact Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.const ([Sym.c] ++ List.replicate (20*p-4) Sym.b))
      ((replicate_sym_primrec .c).comp cnt)) dropLast

theorem paddingRow_primrec (p : Nat) : Primrec (fun x : Nat × Nat => paddingRow p x.1 x.2) := by
  let α := Nat × Nat
  have eq : PrimrecPred (fun x : α => x.2 = 0) := Primrec.eq.comp Primrec.snd (Primrec.const 0)
  have cnt : Primrec (fun x : α => x.1-21*p) := Primrec.nat_sub.comp Primrec.fst (Primrec.const _)
  have cnt1 : Primrec (fun x : α => x.1-21*p+1) := Primrec.nat_add.comp cnt (Primrec.const 1)
  have a := Primrec.list_append.comp (Primrec.const ((paddingWord p).drop 1))
    ((replicate_sym_primrec .c).comp cnt1)
  have b := Primrec.list_append.comp (Primrec.const (paddingWord p))
    ((replicate_sym_primrec .c).comp cnt)
  exact Primrec.ite eq a b

theorem oneRow_primrec (h : Nat) (f : Nat → List Bool) (hf : Primrec f) :
    Primrec (fun x : Nat × Nat => oneRow x.1 h x.2 f) := by
  let α := Nat × Nat
  have eqh : PrimrecPred (fun x : α => x.2 = h) := Primrec.eq.comp Primrec.snd (Primrec.const h)
  have eq0 : PrimrecPred (fun x : α => x.2 = 0) := Primrec.eq.comp Primrec.snd (Primrec.const 0)
  have v : Primrec (fun x : α => f x.2) := hf.comp Primrec.snd
  have sh : Primrec (fun x : α => shortWord (f x.2)) := shortWord_primrec.comp v
  have count : Primrec (fun x : α => x.1 - 21*(f x.2).length) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.nat_mul.comp (Primrec.const 21) (Primrec.list_length.comp v))
  have ordinary := Primrec.list_append.comp sh ((replicate_sym_primrec .c).comp count)
  have wrap := Primrec.list_append.comp (Primrec.list_drop.comp (Primrec.const 1) sh)
    ((replicate_sym_primrec .c).comp (Primrec.nat_add.comp count (Primrec.const 1)))
  have special : Primrec (fun x : α => [Sym.b, Sym.b] ++ List.replicate (x.1-2) Sym.c) := Primrec.list_append.comp (Primrec.const [Sym.b, Sym.b])
    ((replicate_sym_primrec .c).comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)))
  exact Primrec.ite eqh special (Primrec.ite eq0 wrap ordinary)

theorem track_primrec (p h : Nat) (f : Nat → List Bool) (hf : Primrec f) :
    Primrec (fun x : Nat × List Bool × Nat => track p x.1 h x.2.1 f x.2.2) := by
  let α := Nat × List Bool × Nat
  have s : Primrec (fun x : α => x.1) := Primrec.fst
  have w : Primrec (fun x : α => x.2.1) := Primrec.fst.comp Primrec.snd
  have i : Primrec (fun x : α => x.2.2) := Primrec.snd.comp Primrec.snd
  have mod : Primrec (fun x : α => x.2.2 % 20) := Primrec.nat_mod.comp i (Primrec.const 20)
  have e0 : PrimrecPred (fun x : α => x.2.2 = 0) := Primrec.eq.comp i (Primrec.const 0)
  have e4 : PrimrecPred (fun x : α => x.2.2 % 20 = 4) := Primrec.eq.comp mod (Primrec.const 4)
  have e16 : PrimrecPred (fun x : α => x.2.2 % 20 = 16) := Primrec.eq.comp mod (Primrec.const 16)
  have e12 : PrimrecPred (fun x : α => x.2.2 % 20 = 12) := Primrec.eq.comp mod (Primrec.const 12)
  have e8 : PrimrecPred (fun x : α => x.2.2 % 20 = 8) := Primrec.eq.comp mod (Primrec.const 8)
  have idx (n : Nat) : Primrec (fun x : α => (20*p-x.2.2-n)/20) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.const _) i)
      (Primrec.const n)) (Primrec.const 20)
  have a := (inputRow_primrec p).comp (s.pair w)
  have b := (replicate_sym_primrec .c).comp s
  have c := (paddingRow_primrec p).comp (s.pair (idx 4))
  have d := (paddingRow_primrec p).comp (s.pair (idx 8))
  have e := (oneRow_primrec h f hf).comp (s.pair (idx 12))
  have z := (replicate_sym_primrec .b).comp s
  exact Primrec.ite e0 a (Primrec.ite e4 b (Primrec.ite e16 c (Primrec.ite e12 d (Primrec.ite e8 e z))))

theorem word_primrec (p h : Nat) (f : Nat → List Bool) (hf : Primrec f) :
    Primrec (fun x : Nat × List Bool => word p x.1 h x.2 f) := by
  let α := Nat × List Bool
  have s : Primrec (fun x : α => x.1) := Primrec.fst
  have w : Primrec (fun x : α => x.2) := Primrec.snd
  have indices : Primrec (fun x : α => List.range (x.1*(20*p))) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp s (Primrec.const _))
  have entry : Primrec₂ (fun x : α => fun i : Nat =>
      (track p x.1 h x.2 f (i % (20*p)))[i / (20*p)]?.getD Sym.b) := by
    change Primrec (fun t : α × Nat =>
      (track p t.1.1 h t.1.2 f (t.2 % (20*p)))[t.2 / (20*p)]?.getD Sym.b)
    have row := (track_primrec p h f hf).comp
      ((s.comp Primrec.fst).pair ((w.comp Primrec.fst).pair
        (Primrec.nat_mod.comp Primrec.snd (Primrec.const (20*p)))))
    exact Primrec.option_getD.comp (Primrec.list_getElem?.comp row
      (Primrec.nat_div.comp Primrec.snd (Primrec.const (20*p)))) (Primrec.const _)
  have result := Primrec.list_map indices entry
  apply result.of_eq
  intro x
  simp only [word, interleave, List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

theorem fixed_production_primrec {m k : Nat} (H : Section2Halting.HaltingMachine m k) :
    Primrec (production H) := by
  have h := (word_primrec (program H).period (halt H).val _ (fixed_app_primrec (program H))).comp
    ((fixed_size_primrec H).pair (cyclic_seed_queue_primrec H))
  exact h

/-- Conditional computability endpoint, explicitly leaving only the production proof. -/
theorem middle_primrec_of_production {m k : Nat} (H : Section2Halting.HaltingMachine m k)
    (h : Primrec (production H)) : Primrec (middle H) := by
  have d := Primrec.list_drop.comp (Primrec.const 1) h
  have t := Primrec.list_take.comp
    (Primrec.nat_sub.comp (Primrec.list_length.comp d) (Primrec.const 1)) d
  exact t.of_eq (fun _ => List.dropLast_eq_take.symm)

theorem fixed_middle_primrec {m k : Nat} (H : Section2Halting.HaltingMachine m k) :
    Primrec (middle H) := middle_primrec_of_production H (fixed_production_primrec H)

theorem fixed_pairs_primrec {m k : Nat} (H : Section2Halting.HaltingMachine m k) :
    Primrec (pairs H) := by
  let α := List (Fin (k+1))
  let β := 20*(program H).period
  have f : Primrec (code β) := Primrec.dom_finite _
  have enc : Primrec (fun x : α => encode β (middle H x)) :=
    Primrec.list_flatMap (fixed_middle_primrec H) (f.comp Primrec.snd).to₂
  have low : Primrec (fun x : α => [true] ++ encode β (middle H x) ++ [true, false]) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const [true]) enc) (Primrec.const [true,false])
  have a := (Primrec.const [true]).pair low
  have d : Primrec (fun _ : α => (code β .b ++ code β .b, [false,true,false])) := Primrec.const _
  have c : Primrec (fun _ : α => ([true], [false])) := Primrec.const _
  have e : Primrec (fun _ : α => (code β .b, [false])) := Primrec.const _
  have result := Primrec.list_cons.comp a (Primrec.list_cons.comp d
    (Primrec.list_cons.comp c (Primrec.list_cons.comp e (Primrec.const []))))
  exact result

theorem fixed_pairs_computable {m k : Nat} (H : Section2Halting.HaltingMachine m k) :
    Computable (pairs H) := (fixed_pairs_primrec H).to_comp

def Solvable (ps : List (Word × Word)) : Prop :=
  ps.length = 4 ∧ ∃ xs, indexedSolution ps xs

def EncodedSolvable (n : Nat) : Prop := Solvable (Pcp5Lean.PCP5Problem.decodeInstance n)

theorem source_iff_solvable {m k : Nat} (H : Section2Halting.HaltingMachine m k)
    (input : List (Fin (k+1))) : Pcp5Lean.EndToEnd.sourceHalts H input ↔ Solvable (pairs H input) := by
  constructor
  · intro h; exact ⟨pairs_length H input, (source_iff_indexed H input).mp h⟩
  · intro h; exact (source_iff_indexed H input).mpr h.2

theorem fixed_reduction {α : Type*} [Primcodable α] {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : α → List (Fin (k+1)))
    (hi : Computable input) :
    (fun x => Pcp5Lean.EndToEnd.sourceHalts H (input x)) ≤₀ Solvable := by
  refine ⟨fun x => pairs H (input x), (fixed_pairs_computable H).comp hi, ?_⟩
  intro x
  exact source_iff_solvable H (input x)

theorem reduction_encoded {α : Type*} [Primcodable α] {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : α → List (Fin (k+1)))
    (hi : Computable input) :
    (fun x => Pcp5Lean.EndToEnd.sourceHalts H (input x)) ≤₀ EncodedSolvable := by
  refine ⟨fun x => Pcp5Lean.PCP5Problem.encodeInstance (pairs H (input x)),
    encode_instance_computable.comp ((fixed_pairs_computable H).comp hi), ?_⟩
  intro x
  simpa [EncodedSolvable] using source_iff_solvable H (input x)

theorem encoded_not_computable_of_simulation {m k : Nat}
    (H : Section2Halting.HaltingMachine m k) (input : Nat.Partrec.Code → List (Fin (k+1)))
    (hi : Computable input)
    (simulation : ∀ c, (Nat.Partrec.Code.eval c 0).Dom ↔ Pcp5Lean.EndToEnd.sourceHalts H (input c)) :
    ¬ ComputablePred EncodedSolvable := by
  intro decision
  apply ComputablePred.halting_problem 0
  have h := ComputablePred.computable_of_manyOneReducible (reduction_encoded H input hi) decision
  exact h.of_eq (fun c => (simulation c).symm)

theorem encoded_solvable_not_computable : ¬ ComputablePred EncodedSolvable := by
  classical
  obtain ⟨c, hc⟩ := exists_universal_supported_tm0
  letI : Inhabited Turing.PartrecToTM2.Λ' :=
    ⟨Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt⟩
  let M := Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
  obtain ⟨S, hs⟩ := universal_tm0_finite_support c
  letI : Inhabited {q // q ∈ S} := SupportedTM0.supportInhabited M S hs
  let M' := SupportedTM0.finiteMachine M S hs
  obtain ⟨m, k, H, input, hi, he⟩ := finite_tm0_to_source M'
  let init : Nat.Partrec.Code → List UniversalAlphabet := fun x =>
    Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList [Encodable.encode x])
  have input_comp : Computable (fun x => input (init x)) :=
    (hi.comp universal_tm0_input_primrec).to_comp
  apply encoded_not_computable_of_simulation H (fun x => input (init x)) input_comp
  intro x
  have h₁ := hc x
  have h₂ := SupportedTM0.finiteMachine_eval_dom M S hs (init x)
  have h₃ := he (init x)
  exact h₁.symm.trans (h₂.symm.trans h₃.symm)

theorem solvable_not_computable : ¬ ComputablePred Solvable := by
  intro h
  apply encoded_solvable_not_computable
  exact ComputablePred.computable_of_manyOneReducible
    (⟨decodeInstance, decode_instance_computable, fun _ => Iff.rfl⟩ : EncodedSolvable ≤₀ Solvable) h

#print axioms encoded_solvable_not_computable
#print axioms solvable_not_computable
#print axioms fixed_pairs_computable
#print axioms fixed_production_primrec
#print axioms fixed_app_primrec
#print axioms fixed_size_primrec
#print axioms shortWord_primrec
#print axioms middle_primrec_of_production
end NearyPCP4.EffectiveComputability
