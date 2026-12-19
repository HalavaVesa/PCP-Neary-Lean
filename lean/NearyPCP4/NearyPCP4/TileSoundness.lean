import NearyPCP4

/-! General word lemmas for the literal equation (10) tiles. -/
namespace NearyPCP4.TileSoundness
open NearyPCP4

theorem encode_append (β : Nat) (x y : List Sym) :
    encode β (x ++ y) = encode β x ++ encode β y := by
  simp [encode]

theorem encode_cons (β : Nat) (x : Sym) (xs : List Sym) :
    encode β (x :: xs) = code β x ++ encode β xs := by
  simp [encode]

theorem encode_head (β : Nat) (xs : List Sym) :
    encode β xs = [] ∨ ∃ tail, encode β xs = true :: tail := by
  cases xs with
  | nil => left; rfl
  | cons x xs =>
    right
    cases x <;> simp [encode_cons, code]

theorem encode_injective (β : Nat) (hβ : 0 < β) :
    Function.Injective (encode β) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => cases y <;> simp [encode, code] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases x <;> simp [encode, code] at h
    | cons y ys =>
      cases x <;> cases y
      · have ht : encode β xs = encode β ys := by
          have h1 : List.replicate β false ++ encode β xs = List.replicate β false ++ encode β ys := by
            simpa [encode_cons, code] using h
          exact List.append_cancel_left h1
        simp [ih ht]
      · have hb : List.replicate β false = false :: List.replicate (β-1) false := by
          cases β with
          | zero => omega
          | succ n => simp [List.replicate_succ]
        rw [encode_cons, encode_cons] at h
        simp only [code, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
        rw [hb] at h
        rcases encode_head β ys with hh | ⟨tail, hh⟩ <;> rw [hh] at h <;> simp at h
      · have hb : List.replicate β false = false :: List.replicate (β-1) false := by
          cases β with
          | zero => omega
          | succ n => simp [List.replicate_succ]
        rw [encode_cons, encode_cons] at h
        simp only [code, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
        rw [hb] at h
        rcases encode_head β xs with hh | ⟨tail, hh⟩ <;> rw [hh] at h <;> simp at h
      · have ht : encode β xs = encode β ys := by
          simpa [encode_cons, code] using h
        simp [ih ht]

/-- Decoding of every top tile, including both b's of D. -/
def topSymbols (xs : List (Fin 4)) : List Sym :=
  xs.flatMap fun i => match i.val with
    | 0 => [.c]
    | 1 => [.b, .b]
    | 2 => [.c]
    | _ => [.b]

/-- Control reads in chronological order; a D contributes its second b. -/
def controlReads (xs : List (Fin 4)) : List Sym :=
  xs.filterMap fun i => match i.val with
    | 0 => some .c
    | 1 => some .b
    | _ => none

theorem top_encode (β : Nat) (m : List Sym) (xs : List (Fin 4)) :
    top β m xs = encode β (topSymbols xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    simp only [top, topSymbols, List.flatMap_cons, encode_append] at *
    rw [ih]
    rcases i with ⟨i, bound⟩
    simp only at hi
    rcases hi with hi | hi | hi | hi <;> subst i <;>
      simp [tiles, encode, code, List.append_assoc]


/-- Zero counts before each 1 and after the last 1, retaining the final gap. -/
def zeroGaps : Word → Nat → List Nat
  | [], n => [n]
  | true :: xs, n => n :: zeroGaps xs 0
  | false :: xs, n => zeroGaps xs (n+1)

theorem zeroGaps_zeros (k n : Nat) (xs : Word) :
    zeroGaps (List.replicate k false ++ xs) n = zeroGaps xs (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, zeroGaps]
    rw [ih]
    congr 1 <;> omega

theorem zeroGaps_encode (β n : Nat) (xs : List Sym) :
    zeroGaps (encode β xs) n = n :: xs.map (fun x => match x with | .b => β | .c => 0) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | b =>
      simp only [encode_cons, code, List.cons_append, zeroGaps, zeroGaps_zeros, Nat.zero_add,
        List.map_cons]
      rw [ih]
    | c =>
      simp only [encode_cons, code, List.cons_append, List.nil_append, zeroGaps, List.map_cons]
      rw [ih]

/-- Any exhibited zero run between two 1s, or following the last 1,
occurs in the global scan, even if the prefix is top-ahead or already equal. -/
theorem zeroGaps_contains_boundary (pre suf : Word) (k n : Nat)
    (hend : suf = [] ∨ ∃ rest, suf = true :: rest) :
    k ∈ zeroGaps (pre ++ [true] ++ List.replicate k false ++ suf) n := by
  induction pre generalizing n with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.nil_append, zeroGaps, zeroGaps_zeros,
      Nat.zero_add, List.mem_cons]
    rcases hend with rfl | ⟨rest, rfl⟩ <;> simp [zeroGaps]
  | cons a pre ih =>
    cases a <;> simp only [List.cons_append, zeroGaps]
    · exact ih (n+1)
    · exact List.mem_cons_of_mem _ (ih 0)

/-- A complete ordinary match forces every zero gap in the bottom row to
have size either zero or β, including its final gap. -/
theorem solution_zero_gaps (β : Nat) (m : List Sym) (xs : List (Fin 4))
    (h : solution β m xs) (k : Nat) (hk : k ∈ zeroGaps (bot β m xs) 0) :
    k = 0 ∨ k = β := by
  rw [← h.2, top_encode, zeroGaps_encode] at hk
  simp only [List.mem_cons, List.mem_map] at hk
  rcases hk with hk | ⟨x, _, hx⟩
  · exact Or.inl hk
  · cases x <;> simp_all

/-- Boundary counts are forced by global equality, with no condition on
intermediate prefixes. The suffix may be empty or start with any tile. -/
theorem solution_positive_gap (β : Nat) (m : List Sym) (xs : List (Fin 4))
    (h : solution β m xs) (pre suf : Word) (k : Nat) (hk : 0 < k)
    (hword : bot β m xs = pre ++ [true] ++ List.replicate k false ++ suf)
    (hend : suf = [] ∨ ∃ rest, suf = true :: rest) : k = β := by
  have hm : k ∈ zeroGaps (bot β m xs) 0 := by
    rw [hword]
    exact zeroGaps_contains_boundary pre suf k 0 hend
  rcases solution_zero_gaps β m xs h k hm with hz | hb
  · omega
  · exact hb

/-- Deletion indices have one zero on their bottom side. -/
def deletion (i : Fin 4) : Prop := i.val = 2 ∨ i.val = 3

theorem bot_append (β : Nat) (m : List Sym) (xs ys : List (Fin 4)) :
    bot β m (xs ++ ys) = bot β m xs ++ bot β m ys := by simp [bot]

theorem deletion_bottom (β : Nat) (m : List Sym) (ds : List (Fin 4))
    (hd : ∀ i ∈ ds, deletion i) : bot β m ds = List.replicate ds.length false := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    have hi := hd i (by simp)
    have ht : ∀ i ∈ ds, deletion i := by intro i h; exact hd i (by simp [h])
    simp only [bot, List.flatMap_cons]
    change (tiles β m i).2 ++ bot β m ds = _
    rw [ih ht]
    rcases i with ⟨i, bound⟩
    rcases hi with hi | hi <;> simp only at hi <;> subst i <;>
      simp [tiles, List.replicate_succ]

/-- Every control bottom ends with the marker 10. -/
theorem control_bottom (β : Nat) (m : List Sym) (i : Fin 4)
    (hi : i.val = 0 ∨ i.val = 1) :
    ∃ pre, bot β m [i] = pre ++ [true, false] := by
  rcases i with ⟨i, bound⟩
  simp only at hi
  rcases hi with hi | hi <;> subst i
  · exact ⟨[true] ++ encode β m, by simp [bot, tiles]⟩
  · exact ⟨[false], by rfl⟩

/-- Between consecutive controls, any number of C₀/B₀ tiles is permitted
as input; the complete word equation forces the exact count. -/
theorem control_spacing (β : Nat) (m : List Sym) (xs pre ds suf : List (Fin 4))
    (i j : Fin 4) (hsol : solution β m xs)
    (hxs : xs = pre ++ [i] ++ ds ++ [j] ++ suf)
    (hi : i.val = 0 ∨ i.val = 1)
    (hj : j.val = 0 ∨ j.val = 1)
    (hd : ∀ t ∈ ds, deletion t) :
    (j.val = 0 ∧ ds.length + 1 = β) ∨
      (j.val = 1 ∧ ds.length + 2 = β) := by
  obtain ⟨pfx, hp⟩ := control_bottom β m i hi
  have hdel := deletion_bottom β m ds hd
  have hh : bot β m xs = (bot β m pre ++ pfx) ++ [true] ++
      List.replicate (ds.length + (if j.val = 0 then 1 else 2)) false ++
      (if j.val = 0 then bot β m ([j] ++ suf) else
        true :: false :: bot β m suf) := by
    rw [hxs]
    simp only [bot_append, hp, hdel]
    rcases j with ⟨j, bound⟩
    simp only at hj
    rcases hj with hj | hj <;> subst j
    · simp [bot, tiles, List.replicate_succ, List.append_assoc]
    · simp [bot, tiles, List.replicate_succ, List.append_assoc]
      induction ds.length with
      | zero => rfl
      | succ n ih => simpa [List.replicate_succ] using congrArg (List.cons false) ih
  have hsuf : (if j.val = 0 then bot β m ([j] ++ suf) else
      true :: false :: bot β m suf) = [] ∨ ∃ rest,
      (if j.val = 0 then bot β m ([j] ++ suf) else
        true :: false :: bot β m suf) = true :: rest := by
    rcases j with ⟨j, bound⟩
    simp only at hj
    rcases hj with hj | hj <;> subst j
    · right; simp [bot, tiles]
    · right; exact ⟨_, rfl⟩
  have hg := solution_positive_gap β m xs hsol (bot β m pre ++ pfx)
    (if j.val = 0 then bot β m ([j] ++ suf) else true :: false :: bot β m suf)
    (ds.length + (if j.val = 0 then 1 else 2)) (by split <;> omega) hh hsuf
  rcases hj with hj | hj
  · left; simp [hj] at hg; exact ⟨hj, hg⟩
  · right; have hn : j.val ≠ 0 := by omega
    simp [hn] at hg; exact ⟨hj, hg⟩

/-- The final control is followed by exactly β−1 deletions. -/
theorem final_control_spacing (β : Nat) (m : List Sym) (xs pre ds : List (Fin 4))
    (i : Fin 4) (hsol : solution β m xs)
    (hxs : xs = pre ++ [i] ++ ds)
    (hi : i.val = 0 ∨ i.val = 1) (hd : ∀ t ∈ ds, deletion t) :
    ds.length + 1 = β := by
  obtain ⟨pfx, hp⟩ := control_bottom β m i hi
  have hdel := deletion_bottom β m ds hd
  have hh : bot β m xs = (bot β m pre ++ pfx) ++ [true] ++
      List.replicate (ds.length + 1) false ++ [] := by
    rw [hxs]
    change bot β m (pre ++ [i] ++ ds) = _
    rw [bot_append, bot_append, hp, hdel]
    simp [List.replicate_succ, List.append_assoc]
  exact solution_positive_gap β m xs hsol (bot β m pre ++ pfx) []
    (ds.length + 1) (by omega) hh (Or.inl rfl)

/-- Decoded top words of deletion tiles consist of one source symbol each. -/
theorem deletion_top_length (ds : List (Fin 4))
    (hd : ∀ i ∈ ds, deletion i) : (topSymbols ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    have hi := hd i (by simp)
    have ht : ∀ i ∈ ds, deletion i := by intro i h; exact hd i (by simp [h])
    change ((match i.val with
      | 0 => [Sym.c]
      | 1 => [Sym.b, Sym.b]
      | 2 => [Sym.c]
      | _ => [Sym.b]) ++ topSymbols ds).length = ds.length + 1
    rw [List.length_append, ih ht]
    rcases i with ⟨i, bound⟩
    rcases hi with hi | hi <;> simp only at hi <;> subst i <;> simp [Nat.add_comm]

/-- When A is followed by deletions and D, D's first b completes the
current block and its second b is exactly at the next read position. -/
theorem d_second_b_position (β : Nat) (m : List Sym)
    (xs pre ds suf : List (Fin 4)) (hsol : solution β m xs)
    (hxs : xs = pre ++ [(0 : Fin 4)] ++ ds ++ [(1 : Fin 4)] ++ suf)
    (hd : ∀ t ∈ ds, deletion t) :
    (topSymbols ([(0 : Fin 4)] ++ ds ++ [(1 : Fin 4)]))[β]? = some Sym.b := by
  have hs := control_spacing β m xs pre ds suf 0 1 hsol hxs (Or.inl rfl) (Or.inr rfl) hd
  have hcount : ds.length + 2 = β := by rcases hs with ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
  have hdlen := deletion_top_length ds hd
  have hw : topSymbols ([(0 : Fin 4)] ++ ds ++ [(1 : Fin 4)]) =
      [Sym.c] ++ topSymbols ds ++ [Sym.b, Sym.b] := by
    simp only [topSymbols, List.flatMap_cons, List.flatMap_append, List.flatMap_nil]
    rfl
  rw [hw, List.getElem?_append]
  have hn : ¬ β < ([Sym.c] ++ topSymbols ds).length := by simp [hdlen]; omega
  simp only [hn, ↓reduceIte]
  have hoff : β - ([Sym.c] ++ topSymbols ds).length = 1 := by simp [hdlen]; omega
  simp only [List.length_append, List.length_cons, List.length_nil] at hoff ⊢
  rw [hoff]
  rfl

/-- A list of prospective read symbols determines the appended productions. -/
def productions (prod : Sym → List Sym) (reads : List Sym) : List Sym :=
  reads.flatMap prod

/-- The suffix identity used when a live queue is extended by one production. -/
theorem queue_prefix_step (β offset : Nat) (prod : Sym → List Sym)
    (pre : List Sym) (a : Sym) (hoff : offset ≤ pre.length) (hread : (pre.drop offset).head? = some a)
    (hlive : β ≤ (pre.drop offset).length) :
    fifoStep β prod (pre.drop offset) ((pre ++ prod a).drop (offset + β)) := by
  obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp hread
  refine ⟨a, rest, hr, hlive, ?_⟩
  have hle : offset + β ≤ pre.length := by
    simp only [List.length_drop] at hlive
    omega
  rw [List.drop_append_of_le_length hle, List.drop_drop]

/-- If a global production word has the prescribed read letters and exact
length, its prefix/queue evolution reaches a short queue. No assumptions on
intermediate PCP prefixes or on the production words are made. -/
theorem prefix_plan_halts (β : Nat) (hβ : 0 < β) (prod : Sym → List Sym)
    (reads : List Sym) (pre : List Sym) (offset : Nat)
    (hoff : offset ≤ pre.length)
    (hlen : (pre ++ productions prod reads).length = offset + reads.length * β)
    (halign : ∀ j, j < reads.length →
      (pre ++ productions prod reads)[offset + j * β]? = reads[j]?) :
    ∃ n w, fifoRun β prod n (pre.drop offset) w ∧ w.length < β := by
  induction reads generalizing pre offset with
  | nil =>
    have heq : pre.length = offset := by simpa [productions] using hlen
    refine ⟨0, pre.drop offset, fifoRun.zero _, ?_⟩
    simp only [List.length_drop]
    omega
  | cons a reads ih =>
    by_cases hs : (pre.drop offset).length < β
    · exact ⟨0, pre.drop offset, fifoRun.zero _, hs⟩
    · have hlive : β ≤ (pre.drop offset).length := by omega
      have hle : offset + β ≤ pre.length := by
        simp only [List.length_drop] at hlive
        omega
      have hhead : (pre.drop offset).head? = some a := by
        have h0 := halign 0 (by simp)
        simp only [Nat.zero_mul, Nat.add_zero, List.getElem?_cons_zero] at h0
        rw [List.getElem?_append_left (by omega)] at h0
        simpa [List.head?_drop] using h0
      have hstep := queue_prefix_step β offset prod pre a hoff hhead hlive
      have hext : pre ++ productions prod (a :: reads) =
          (pre ++ prod a) ++ productions prod reads := by simp [productions, List.append_assoc]
      have hlen' : ((pre ++ prod a) ++ productions prod reads).length =
          (offset + β) + reads.length * β := by
        rw [← hext, hlen]
        simp only [List.length_cons, Nat.succ_mul]
        omega
      have halign' : ∀ j, j < reads.length →
          ((pre ++ prod a) ++ productions prod reads)[(offset + β) + j * β]? = reads[j]? := by
        intro j hj
        have h := halign (j+1) (by simp; omega)
        rw [hext] at h
        simpa [Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      have hoff' : offset + β ≤ (pre ++ prod a).length := by simp; omega
      obtain ⟨n, w, hw, hshort⟩ := ih (pre ++ prod a) (offset + β) hoff' hlen' halign'
      exact ⟨n+1, w, fifoRun.cons hstep hw, hshort⟩

theorem fifoRun_reaches (β : Nat) (m : List Sym) {n : Nat} {w v : List Sym}
    (h : fifoRun β (binaryProduction (Sym.c :: m ++ [Sym.b])) n w v) :
    reaches β m n w = some v := by
  induction h with
  | zero => rfl
  | cons hstep hrun ih =>
    simp only [reaches, (fifoStep_tagStep β m _ _).mp hstep, Option.bind_some]
    exact ih

/-- Discharges the entire raw tag argument once the *global* word/position
facts have been obtained from the ordinary match. The three hypotheses are
not asserted to hold for arbitrary sequences. -/
theorem matched_plan_halts (β : Nat) (m : List Sym) (xs : List (Fin 4))
    (hβ : 0 < β) (hU : β ≤ (Sym.c :: m ++ [Sym.b]).length)
    (hsol : solution β m xs)
    (hbot : bot β m xs = encode β
      ((Sym.c :: m ++ [Sym.b]) ++ productions (binaryProduction (Sym.c :: m ++ [Sym.b]))
        ((controlReads xs).drop 1)))
    (hlen : (topSymbols xs).length = β + ((controlReads xs).drop 1).length * β)
    (halign : ∀ j, j < ((controlReads xs).drop 1).length →
      (topSymbols xs)[β + j * β]? = ((controlReads xs).drop 1)[j]?) :
    halts β m := by
  have heq : topSymbols xs = (Sym.c :: m ++ [Sym.b]) ++
      productions (binaryProduction (Sym.c :: m ++ [Sym.b])) ((controlReads xs).drop 1) := by
    apply encode_injective β hβ
    rw [← top_encode, hsol.2, hbot]
  have hlen' : ((Sym.c :: m ++ [Sym.b]) ++
      productions (binaryProduction (Sym.c :: m ++ [Sym.b])) ((controlReads xs).drop 1)).length =
      β + ((controlReads xs).drop 1).length * β := by rw [← heq]; exact hlen
  have halign' : ∀ j, j < ((controlReads xs).drop 1).length →
      ((Sym.c :: m ++ [Sym.b]) ++ productions (binaryProduction (Sym.c :: m ++ [Sym.b]))
        ((controlReads xs).drop 1))[β + j * β]? = ((controlReads xs).drop 1)[j]? := by
    rw [← heq]
    exact halign
  obtain ⟨n, w, hw, hs⟩ := prefix_plan_halts β hβ
    (binaryProduction (Sym.c :: m ++ [Sym.b])) ((controlReads xs).drop 1)
    (Sym.c :: m ++ [Sym.b]) β hU hlen' halign'
  exact ⟨n, w, fifoRun_reaches β m hw, hs⟩

#print axioms encode_injective
#print axioms top_encode
#print axioms solution_zero_gaps
#print axioms solution_positive_gap
#print axioms control_spacing
#print axioms final_control_spacing
#print axioms deletion_top_length
#print axioms d_second_b_position
#print axioms queue_prefix_step
#print axioms prefix_plan_halts
#print axioms fifoRun_reaches
#print axioms matched_plan_halts

end NearyPCP4.TileSoundness
