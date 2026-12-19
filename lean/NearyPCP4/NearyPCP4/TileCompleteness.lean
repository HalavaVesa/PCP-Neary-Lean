import NearyPCP4

/-! Literal equation (10): compositional word equations for forward tile paths. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.TileCompleteness
open NearyPCP4

abbrev Z (n : Nat) : Word := List.replicate n false
abbrev B (β : Nat) : Word := code β .b

def deletion : Sym → Fin 4 | .b => 3 | .c => 2
def deletions (x : List Sym) : List (Fin 4) := x.map deletion

def residual (β : Nat) (x : List Sym) : Word :=
  B β ++ encode β x ++ [true] ++ Z (β-1)

@[simp] theorem encode_append (β : Nat) (x y : List Sym) :
    encode β (x ++ y) = encode β x ++ encode β y := by simp [encode]
@[simp] theorem top_append (β : Nat) (m : List Sym) (x y : List (Fin 4)) :
    top β m (x ++ y) = top β m x ++ top β m y := by simp [top]
@[simp] theorem bot_append (β : Nat) (m : List Sym) (x y : List (Fin 4)) :
    bot β m (x ++ y) = bot β m x ++ bot β m y := by simp [bot]

@[simp] theorem deletion_top (β : Nat) (m x : List Sym) :
    top β m (deletions x) = encode β x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have he : deletions (a :: x) = deletion a :: deletions x := rfl
    rw [he]
    change (tiles β m (deletion a)).1 ++ top β m (deletions x) = _
    rw [ih]
    cases a <;> rfl

@[simp] theorem deletion_bot (β : Nat) (m x : List Sym) :
    bot β m (deletions x) = Z x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have he : deletions (a :: x) = deletion a :: deletions x := rfl
    rw [he]
    change (tiles β m (deletion a)).2 ++ bot β m (deletions x) = _
    rw [ih]
    cases a <;> rfl

/-- Abstract word-equation composition; it imposes no prefix-comparability premise. -/
theorem compose {a b c d r s : Word}
    (h : a ++ r = b) (k : c ++ s = r ++ d) :
    (a ++ c) ++ s = b ++ d := by
  simp only [List.append_assoc]
  rw [k, ← List.append_assoc, h]

/-- Prefix word-equation representation of a partial ordinary PCP sequence. -/
def represents (β : Nat) (m : List Sym) (is : List (Fin 4)) (r : Word) : Prop :=
  top β m is ++ r = bot β m is

theorem represents_append (β : Nat) (m : List Sym) (is js : List (Fin 4)) (r s : Word)
    (h : represents β m is r) (k : top β m js ++ s = r ++ bot β m js) :
    represents β m (is ++ js) s := by
  simpa [represents] using compose h k

theorem represents_solution (β : Nat) (m : List Sym) (is : List (Fin 4))
    (hn : is ≠ []) (h : represents β m is []) : solution β m is := by
  exact ⟨hn, by simpa [represents] using h⟩

/-- Startup uses exactly A followed by the literal deletion tiles. -/
theorem startup (β : Nat) (x y : List Sym) (hx : x.length = β-2)
    (hβ : 2 ≤ β) :
    represents β (x ++ [.b] ++ y) (0 :: deletions x) (residual β y) := by
  unfold represents
  have htop : top β (x ++ [.b] ++ y) (0 :: deletions x) = [true] ++ encode β x := by
    change [true] ++ top β _ (deletions x) = _
    rw [deletion_top]
  have hbot : bot β (x ++ [.b] ++ y) (0 :: deletions x) =
      [true] ++ encode β (x ++ [.b] ++ y) ++ [true, false] ++ Z x.length := by
    change ([true] ++ encode β (x ++ [.b] ++ y) ++ [true, false]) ++ bot β _ (deletions x) = _
    rw [deletion_bot]
  rw [htop, hbot, hx]
  have hz : false :: Z (β-2) = Z (β-1) := by
    have he : β - 1 = (β - 2) + 1 := by omega
    simp [he, Z, List.replicate_succ]
  simp only [residual, encode, code, B, List.append_assoc]
  simp only [List.cons_append, List.nil_append] at *
  rw [hz]
  simp [List.flatMap_append, code, List.append_assoc]

/-- Startup identifies the actual initial tag queue, not merely a word equation. -/
theorem startup_initial (β : Nat) (x y : List Sym) (hx : x.length = β-2)
    (hβ : 2 ≤ β) :
    initial β (x ++ [.b] ++ y) = y ++ [.b] ∧
    represents β (x ++ [.b] ++ y) (0 :: deletions x) (residual β y) := by
  constructor
  · unfold initial
    have he : β = 1 + x.length + 1 := by omega
    rw [he]
    simp [List.drop_append, List.append_assoc]
  · exact startup β x y hx hβ

/-- Exact b-read tile equation, with the terminal remainder kept explicit. -/
theorem b_control (β : Nat) (m x : List Sym) (t : Word)
    (hx : x.length = β-2) (hβ : 2 ≤ β) :
    top β m (1 :: deletions x) ++ (t ++ [false, true] ++ Z (β-1)) =
      (B β ++ B β ++ encode β x ++ t) ++ bot β m (1 :: deletions x) := by
  have hz : false :: Z (β-2) = Z (β-1) := by
    have he : β-1 = (β-2)+1 := by omega
    simp [he, Z, List.replicate_succ]
  have ht : top β m (1 :: deletions x) = B β ++ B β ++ encode β x := by
    change (B β ++ B β) ++ top β m (deletions x) = _
    rw [deletion_top]
  have hb : bot β m (1 :: deletions x) = [false,true,false] ++ Z (β-2) := by
    change [false,true,false] ++ bot β m (deletions x) = _
    rw [deletion_bot, hx]
  rw [ht, hb]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hz]

/-- Exact c-read equation, using B₀, A, then deletion tiles. -/
theorem c_control (β : Nat) (m x : List Sym) (t : Word)
    (hx : x.length = β-2) (hβ : 2 ≤ β) :
    top β m (3 :: 0 :: deletions x) ++
        (t ++ [false, true] ++ encode β m ++ [true] ++ Z (β-1)) =
      (B β ++ [true] ++ encode β x ++ t) ++ bot β m (3 :: 0 :: deletions x) := by
  have hz : false :: Z (β-2) = Z (β-1) := by
    have he : β-1 = (β-2)+1 := by omega
    simp [he, Z, List.replicate_succ]
  have ht : top β m (3 :: 0 :: deletions x) = B β ++ [true] ++ encode β x := by
    change B β ++ ([true] ++ top β m (deletions x)) = _
    rw [deletion_top, List.append_assoc]
  have hb : bot β m (3 :: 0 :: deletions x) =
      [false,true] ++ encode β m ++ [true,false] ++ Z (β-2) := by
    change [false] ++ ([true] ++ encode β m ++ [true,false] ++ bot β m (deletions x)) = _
    rw [deletion_bot, hx]
    simp [List.append_assoc]
  rw [ht, hb]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hz]

theorem encode_bs (β n : Nat) : encode β (List.replicate n .b) =
    (List.replicate n (B β)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, encode, List.flatMap_cons, List.flatten_cons] at *
    rw [ih]

theorem repeat_commute (w : Word) (n : Nat) :
    w ++ (List.replicate n w).flatten = (List.replicate n w).flatten ++ w := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    calc
      w ++ (w ++ (List.replicate n w).flatten) = w ++ ((List.replicate n w).flatten ++ w) := by rw [ih]
      _ = (w ++ (List.replicate n w).flatten) ++ w := by simp [List.append_assoc]

/-- General endpoint: D and β−1 copies of B₀ close the residual. -/
theorem drain (β : Nat) (m : List Sym) (hβ : 2 ≤ β) :
    top β m (1 :: List.replicate (β-1) 3) =
      residual β (List.replicate (β-2) .b) ++
        bot β m (1 :: List.replicate (β-1) 3) := by
  have hn : β-1 = (β-2)+1 := by omega
  have hd : List.replicate (β-1) (3 : Fin 4) =
      deletions (List.replicate (β-1) .b) := by
    simp [deletions, deletion, List.map_replicate]
  have ht : top β m (1 :: List.replicate (β-1) 3) =
      B β ++ B β ++ (List.replicate (β-1) (B β)).flatten := by
    rw [hd]
    change (B β ++ B β) ++ top β m (deletions _) = _
    rw [deletion_top, encode_bs]
  have hb : bot β m (1 :: List.replicate (β-1) 3) =
      [false,true,false] ++ Z (β-1) := by
    rw [hd]
    change [false,true,false] ++ bot β m (deletions _) = _
    rw [deletion_bot]
    simp
  rw [ht, hb]
  unfold residual
  rw [encode_bs]
  conv => lhs; rw [hn, List.replicate_succ, List.flatten_cons]
  have hz : [true] ++ Z (β-1) ++ ([false,true,false] ++ Z (β-1)) = B β ++ B β := by
    have he : β = (β-1)+1 := by omega
    have hz1 : Z (β-1) ++ [false] = Z β := by
      change List.replicate (β-1) false ++ [false] = List.replicate β false
      conv => rhs; rw [he, List.replicate_succ']
    have hz2 : false :: Z (β-1) = Z β := by
      change false :: List.replicate (β-1) false = List.replicate β false
      conv => rhs; rw [he, List.replicate_succ]
    simp only [List.cons_append, List.nil_append]
    change true :: (Z (β-1) ++ (false :: true :: false :: Z (β-1))) =
      true :: (Z β ++ (true :: Z β))
    rw [hz2]
    have : Z (β-1) ++ (false :: true :: Z β) =
        (Z (β-1) ++ [false]) ++ (true :: Z β) := by simp [List.append_assoc]
    rw [this, hz1]
  simp only [List.append_assoc]
  rw [← List.append_assoc [true], hz]
  have hc := repeat_commute (B β) (β-2)
  have hcc : B β ++ (B β ++ (List.replicate (β-2) (B β)).flatten) =
      (List.replicate (β-2) (B β)).flatten ++ (B β ++ B β) := by
    rw [hc, ← List.append_assoc, hc, List.append_assoc]
  exact congrArg (fun q => B β ++ q) hcc


/-- An encoded all-b terminal queue yields an ordinary nonempty PCP match. -/
theorem terminal_solution (β : Nat) (m : List Sym) (is : List (Fin 4))
    (hβ : 2 ≤ β)
    (h : represents β m is (residual β (List.replicate (β-2) .b))) :
    solution β m (is ++ (1 :: List.replicate (β-1) 3)) := by
  apply represents_solution β m _
  · intro e
    have := congrArg List.length e
    simp at this
  · apply represents_append β m is _ _ [] h
    simpa using drain β m hβ

#print axioms terminal_solution
#print axioms startup_initial
#print axioms startup
#print axioms b_control
#print axioms c_control
#print axioms drain
#print axioms deletion_top
#print axioms deletion_bot
#print axioms represents_append
#print axioms represents_solution
end NearyPCP4.TileCompleteness
