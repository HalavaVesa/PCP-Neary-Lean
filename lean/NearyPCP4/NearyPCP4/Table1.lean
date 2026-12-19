import NearyPCP4

/-! Corrected Table 1, Neary pp. 12--13. No PCP5 compiler is used. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.Table1
open NearyPCP4

def short (v : Bool) : List Sym :=
  List.replicate (if v then 16 else 12) .b ++ [.c] ++
    List.replicate (if v then 4 else 8) .b

def shortWord (w : List Bool) : List Sym := w.flatMap short

def inputRow (β s : Nat) (seed : List Bool) : List Sym :=
  [.c] ++ List.replicate (β-4) .b ++
    List.replicate (s + 4 - (21*seed.length + β)) .c ++ (shortWord seed).dropLast

def epsilonShort : List Sym := List.replicate 8 .b ++ [.c] ++ List.replicate 12 .b

def paddingWord (p : Nat) : List Sym := (List.replicate p epsilonShort).flatten

def paddingRow (p s : Nat) (m : Nat) : List Sym :=
  if m = 0 then
    (paddingWord p).drop 1 ++ List.replicate (s-21*p+1) .c
  else paddingWord p ++ List.replicate (s-21*p) .c

def oneRow (s h m : Nat) (app : Nat → List Bool) : List Sym :=
  if m = h then [.b,.b] ++ List.replicate (s-2) .c
  else if m = 0 then (shortWord (app m)).drop 1 ++
      List.replicate (s-21*(app m).length+1) .c
  else shortWord (app m) ++ List.replicate (s-21*(app m).length) .c

/-- Tracks are indexed zero-based; unspecified and spacing tracks are b. -/
def track (p s h : Nat) (seed : List Bool) (app : Nat → List Bool) (i : Nat) : List Sym :=
  let β := 20*p
  if i = 0 then inputRow β s seed
  else if i % 20 = 4 then List.replicate s .c
  else if i % 20 = 16 then paddingRow p s ((β-i-4)/20)
  else if i % 20 = 12 then paddingRow p s ((β-i-8)/20)
  else if i % 20 = 8 then oneRow s h ((β-i-12)/20) app
  else List.replicate s .b

/-- Row-major interleaving, with a default only for out-of-range row access. -/
def interleave (β s : Nat) (rows : Nat → List Sym) : List Sym :=
  List.ofFn (fun i : Fin (s*β) => (rows (i.val % β))[i.val / β]?.getD .b)

theorem short_length (v : Bool) : (short v).length = 21 := by
  cases v <;> decide

theorem shortWord_length (w : List Bool) : (shortWord w).length = 21*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [shortWord, List.flatMap_cons, List.length_append, short_length] at *
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem shortWord_nonempty (w : List Bool) (hw : w ≠ []) : shortWord w ≠ [] := by
  intro h
  have hlen := shortWord_length w
  rw [h] at hlen
  simp only [List.length_nil] at hlen
  have : w.length = 0 := by omega
  exact hw (List.eq_nil_of_length_eq_zero this)

theorem inputRow_length (β s : Nat) (seed : List Bool)
    (hβ : 4 ≤ β) (hseed : seed ≠ []) (hs : 21*seed.length + β ≤ s+4) :
    (inputRow β s seed).length = s := by
  have hn := shortWord_nonempty seed hseed
  have hl := shortWord_length seed
  have hpos : 1 ≤ (shortWord seed).length := List.length_pos_iff.mpr hn
  simp only [inputRow, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, List.length_dropLast]
  rw [hl]
  have hb : β - 4 + 4 = β := Nat.sub_add_cancel hβ
  omega

theorem paddingRow_length (p s m : Nat) (hp : 0 < p) (hs : 21*p ≤ s) :
    (paddingRow p s m).length = s := by
  have hlall : ∀ p, (paddingWord p).length = 21*p := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih =>
      change (epsilonShort ++ paddingWord p).length = 21*(p+1)
      rw [List.length_append, ih]
      simp [epsilonShort, Nat.mul_add, Nat.add_comm]
  have hl := hlall p
  unfold paddingRow
  split
  · simp only [List.length_append, List.length_drop, List.length_replicate, hl]
    omega
  · simp only [List.length_append, List.length_replicate, hl]
    omega

theorem oneRow_length (s h m : Nat) (app : Nat → List Bool)
    (hs : 2 ≤ s) (hbound : 21*(app m).length ≤ s)
    (hwrap : m = 0 → m ≠ h → app m ≠ []) :
    (oneRow s h m app).length = s := by
  have hl := shortWord_length (app m)
  unfold oneRow
  split
  · simp; omega
  · rename_i hmh
    split
    · rename_i hm
      have hn := shortWord_nonempty (app m) (hwrap hm hmh)
      have hp : 1 ≤ (shortWord (app m)).length := List.length_pos_iff.mpr hn
      simp only [List.length_append, List.length_drop, List.length_replicate, hl]
      omega
    · simp only [List.length_append, List.length_replicate, hl]
      omega

theorem track_length (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hseed : seed ≠ [])
    (hsinput : 21*seed.length + 20*p ≤ s+4) (hsp : 21*p ≤ s)
    (hs2 : 2 ≤ s) (happs : ∀ m, 21*(app m).length ≤ s)
    (hzero : app 0 ≠ []) :
    ∀ i, (track p s h seed app i).length = s := by
  intro i
  unfold track
  split
  · exact inputRow_length _ _ _ (by omega) hseed hsinput
  · split
    · simp
    · split
      · exact paddingRow_length _ _ _ hp hsp
      · split
        · exact paddingRow_length _ _ _ hp hsp
        · split
          · apply oneRow_length _ _ _ _ hs2 (happs _)
            intro hm _
            simpa [hm] using hzero
          · simp

theorem interleave_length (β s : Nat) (rows : Nat → List Sym) :
    (interleave β s rows).length = s*β := by simp [interleave]

theorem interleave_index (β s i j : Nat) (rows : Nat → List Sym)
    (hβ : 0 < β) (hi : i < β) (hj : j < s) (hrow : (rows i).length = s) :
    (interleave β s rows)[j*β+i]? = (rows i)[j]? := by
  have hb : j*β+i < s*β := by
    have hm := Nat.mul_le_mul_right β (show j+1 ≤ s by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  simp only [interleave, List.getElem?_ofFn, hb, dite_true]
  have hm : (j*β+i) % β = i := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hi]
  have hd : (j*β+i) / β = j := by
    rw [Nat.mul_comm j β, Nat.mul_add_div (by omega : 0 < β), Nat.div_eq_of_lt hi]
    omega
  rw [hm, hd]
  have hsome : (rows i)[j]? ≠ none := by
    have hx : j < (rows i).length := by omega
    simp [List.getElem?_eq_getElem hx]
  cases h : (rows i)[j]? with
  | none => exact False.elim (hsome h)
  | some x => simp


def neutralIndex (p m : Nat) := (20*p - 20*m + 4) % (20*p)
def paddingIndex (p m : Nat) := 20*p - 20*m - 4
def zeroIndex (p m : Nat) := 20*p - 20*m - 8
def oneIndex (p m : Nat) := 20*p - 20*m - 12

theorem indices (p m : Nat) (hp : 0 < p) (hm : m < p) :
    neutralIndex p m < 20*p ∧
    paddingIndex p m < 20*p ∧ zeroIndex p m < 20*p ∧ oneIndex p m < 20*p ∧
    neutralIndex p m % 20 = 4 ∧ paddingIndex p m % 20 = 16 ∧
    zeroIndex p m % 20 = 12 ∧ oneIndex p m % 20 = 8 ∧
    (20*p - paddingIndex p m - 4)/20 = m ∧
    (20*p - zeroIndex p m - 8)/20 = m ∧
    (20*p - oneIndex p m - 12)/20 = m := by
  unfold neutralIndex paddingIndex zeroIndex oneIndex
  by_cases hz : m = 0
  · subst m
    have hr : (20*p + 4) % (20*p) = 4 := by
      rw [Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 4 < 20*p)]
      simp [Nat.mod_eq_of_lt (by omega : 4 < 20*p)]
    simp only [Nat.mul_zero, Nat.sub_zero]
    rw [hr]
    have he : 20*p = 20*(p-1)+20 := by omega
    rw [he]
    omega
  · have hr : (20*p-20*m+4) % (20*p) = 20*p-20*m+4 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hr]
    have he : 20*p = 20*(p-m-1) + 20*m + 20 := by omega
    rw [he]
    omega

theorem track_input (p s h : Nat) (seed : List Bool) (app : Nat → List Bool) :
    track p s h seed app 0 = inputRow (20*p) s seed := by
  simp [track]

theorem track_neutral (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) :
    track p s h seed app (neutralIndex p m) = List.replicate s .c := by
  have hx := indices p m hp hm
  have hn : neutralIndex p m ≠ 0 := by
    intro he; rw [he] at hx; simp at hx
  simp [track, hn, hx.2.2.2.2.1]

theorem track_padding (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) :
    track p s h seed app (paddingIndex p m) = paddingRow p s m := by
  have hx := indices p m hp hm
  have hn : paddingIndex p m ≠ 0 := by
    intro he; rw [he] at hx; simp at hx
  simp [track, hn, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.1]

theorem track_zero (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) :
    track p s h seed app (zeroIndex p m) = paddingRow p s m := by
  have hx := indices p m hp hm
  have hn : zeroIndex p m ≠ 0 := by
    intro he; rw [he] at hx; simp at hx
  simp [track, hn, hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.1]

theorem track_one (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) :
    track p s h seed app (oneIndex p m) = oneRow s h m app := by
  have hx := indices p m hp hm
  have hn : oneIndex p m ≠ 0 := by
    intro he; rw [he] at hx; simp at hx
  simp [track, hn, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2]


def word (p s h : Nat) (seed : List Bool) (app : Nat → List Bool) : List Sym :=
  interleave (20*p) s (track p s h seed app)

theorem word_length (p s h : Nat) (seed : List Bool) (app : Nat → List Bool) :
    (word p s h seed app).length = s*(20*p) := interleave_length _ _ _

/-- Each specified track is exactly the sequence of entries at its physical offsets. -/
theorem word_track_sample (p s h i j : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hi : i < 20*p) (hj : j < s)
    (hrow : (track p s h seed app i).length = s) :
    (word p s h seed app)[j*(20*p)+i]? = (track p s h seed app i)[j]? :=
  interleave_index _ _ _ _ _ (by omega) hi hj hrow

/-- Physical reads of a cut short-code block, including the wrap read in its prefix. -/
theorem block_sample_index (p s h m a k : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) (hs : 1 ≤ s) (ha : 4 < a ∧ a ≤ 20)
    (hrow : (track p s h seed app (20*p-20*m+4-a)).length = s)
    (hk : k < s + (if m = 0 then 1 else 0)) :
    ((nearyBlock (word p s h seed app) a).drop (phase p m))[k*(20*p)]? =
      (if m = 0 then .b :: track p s h seed app (20*p-20*m+4-a)
       else track p s h seed app (20*p-20*m+4-a))[k]? := by
  let u := word p s h seed app
  let i := 20*p-20*m+4-a
  have hi : i < 20*p := by dsimp [i]; omega
  have hu : u.length = s*(20*p) := word_length p s h seed app
  rw [List.getElem?_drop]
  by_cases hz : m = 0
  · subst m
    rw [phase_zero p hp]
    simp only [ite_true, Nat.mul_zero, Nat.sub_zero] at hk ⊢
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      unfold nearyBlock
      simp only [List.append_assoc]
      rw [List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_replicate, ha.1]
    | succ k =>
      rw [List.getElem?_cons_succ]
      have hk' : k < s := by omega
      have he : 4 + (k+1)*(20*p) = a + (k*(20*p)+i) := by
        dsimp [i]; simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_mul, Nat.one_mul]; omega
      rw [he]
      unfold nearyBlock
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_replicate, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by rw [hu]; have := Nat.mul_le_mul_right (20*p) (show k+1 ≤ s by omega); simp only [Nat.add_mul, Nat.one_mul] at this; omega)]
      exact word_track_sample p s h i k seed app hp hi hk' hrow
  · have hphase := phase_positive p m (by omega) hm
    rw [hphase]
    simp only [hz, ite_false, Nat.add_zero] at hk ⊢
    have he : 20*(p-m)+4 + k*(20*p) = a + (k*(20*p)+i) := by
      dsimp [i]; omega
    rw [he]
    unfold nearyBlock
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_replicate, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by rw [hu]; have := Nat.mul_le_mul_right (20*p) (show k+1 ≤ s by omega); simp only [Nat.add_mul, Nat.one_mul] at this; omega)]
    exact word_track_sample p s h i k seed app hp hi hk hrow

/-- The complete physical sample list equals the selected row with wrap prefix. -/
theorem block_samples (p s h m a : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) (hs : 1 ≤ s) (ha : 4 < a ∧ a ≤ 20)
    (hrow : (track p s h seed app (20*p-20*m+4-a)).length = s) :
    (List.range (s + (if m = 0 then 1 else 0))).map
      (fun k => (((nearyBlock (word p s h seed app) a).drop (phase p m))[k*(20*p)]?).getD .b) =
    (if m = 0 then .b :: track p s h seed app (20*p-20*m+4-a)
     else track p s h seed app (20*p-20*m+4-a)) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < s + (if m = 0 then 1 else 0)
  · have hr : k < (if m = 0 then .b :: track p s h seed app (20*p-20*m+4-a)
       else track p s h seed app (20*p-20*m+4-a)).length := by
      split <;> simp_all
    rw [List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some]
    rw [block_sample_index p s h m a k seed app hp hm hs ha hrow hk,
      List.getElem?_eq_getElem hr]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by split <;> simp_all)]

#print axioms block_sample_index
#print axioms block_samples

theorem input_samples (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 1 ≤ s) (hrow : (inputRow (20*p) s seed).length = s) :
    ∀ k, k < s-1 →
      ((word p s h seed app).drop (20*p))[k*(20*p)]? =
        ((inputRow (20*p) s seed).drop 1)[k]? := by
  intro k hk
  rw [List.getElem?_drop, List.getElem?_drop]
  have he : 20*p + k*(20*p) = (k+1)*(20*p)+0 := by
    simp [Nat.add_mul, Nat.add_comm]
  rw [he]
  have hr : (track p s h seed app 0).length = s := by simpa [track_input] using hrow
  have ht := word_track_sample p s h 0 (k+1) seed app hp (by omega) (by omega) hr
  simpa [track_input, Nat.add_comm] using ht

theorem startup_first_stage (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 20*p+1 ≤ s)
    (hrow : (inputRow (20*p) s seed).length = s) :
    fifoRun (20*p) (binaryProduction (word p s h seed app)) (s-1)
      ((word p s h seed app).drop (20*p))
      (emit (word p s h seed app) ((inputRow (20*p) s seed).drop 1)) := by
  apply initial_suffix_samples
  · omega
  · exact hs
  · exact word_length _ _ _ _ _
  · rw [word_length]; have : 0 < s := by omega
    exact Nat.mul_pos this (by omega)
  · simp [hrow]
  · exact input_samples p s h seed app hp (by omega) hrow


theorem emit_append (u x y : List Sym) : emit u (x ++ y) = emit u x ++ emit u y := by
  simp [emit, List.flatMap_append]

theorem emit_short (u : List Sym) (v : Bool) :
    emit u (short v) = nearyBlock u (if v then 16 else 12) := by
  cases v
  · exact emit_neary_short u 12
  · exact emit_neary_short u 16

theorem emit_shortWord (u : List Sym) (w : List Bool) :
    emit u (shortWord w) = w.flatMap (fun v => nearyBlock u (if v then 16 else 12)) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    change emit u (short v ++ shortWord w) = _
    simp only [emit_append, emit_short, ih, List.flatMap_cons]

theorem shortWord_ends_b (w : List Bool) (hw : w ≠ []) :
    ∃ x, shortWord w = x ++ [.b] := by
  induction w with
  | nil => contradiction
  | cons v w ih =>
    cases w with
    | nil =>
      cases v <;> simp only [shortWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      · exact ⟨List.replicate 12 .b ++ [.c] ++ List.replicate 7 .b, by decide⟩
      · exact ⟨List.replicate 16 .b ++ [.c] ++ List.replicate 3 .b, by decide⟩
    | cons a tail =>
      obtain ⟨x, hx⟩ := ih (by simp)
      refine ⟨short v ++ x, ?_⟩
      simp only [shortWord, List.flatMap_cons] at hx ⊢
      rw [hx]
      simp [List.append_assoc]

theorem emit_dropLast_shortWord (u : List Sym) (w : List Bool) (hw : w ≠ []) :
    emit u (shortWord w).dropLast = (emit u (shortWord w)).dropLast := by
  obtain ⟨x, hx⟩ := shortWord_ends_b w hw
  rw [hx]
  simp [emit]

theorem input_emission (u : List Sym) (β s : Nat) (seed : List Bool)
    (hseed : seed ≠ []) :
    emit u ((inputRow β s seed).drop 1) =
      List.replicate (β-4) .b ++
      (List.replicate (s+4-(21*seed.length+β)) u).flatten ++
      (seed.flatMap (fun v => nearyBlock u (if v then 16 else 12))).dropLast := by
  change emit u (List.replicate (β-4) .b ++ List.replicate (s+4-(21*seed.length+β)) .c ++ (shortWord seed).dropLast) = _
  rw [emit_append, emit_append, emit_dropLast_shortWord u seed hseed, emit_shortWord]
  simp [emit, List.flatMap_replicate, List.append_assoc]


theorem startup_exact (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 20*p+1 ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p ≤ s+4) :
    fifoRun (20*p) (binaryProduction (word p s h seed app)) (s-1)
      ((word p s h seed app).drop (20*p))
      (List.replicate (20*p-4) .b ++
      (List.replicate (s+4-(21*seed.length+20*p)) (word p s h seed app)).flatten ++
      (seed.flatMap (fun v => nearyBlock (word p s h seed app) (if v then 16 else 12))).dropLast) := by
  have hr := startup_first_stage p s h seed app hp hs
    (inputRow_length _ _ _ (by omega) hseed hsize)
  rw [input_emission _ _ _ _ hseed] at hr
  exact hr


theorem shortWord_starts_b (w : List Bool) (hw : w ≠ []) :
    ∃ xs, shortWord w = .b :: xs := by
  cases w with
  | nil => contradiction
  | cons v tail =>
    cases v <;> exact ⟨_, rfl⟩

theorem emit_restore_head (u xs : List Sym) (h : ∃ tail, xs = .b :: tail) :
    emit u (.b :: xs.drop 1) = emit u xs := by
  obtain ⟨tail, rfl⟩ := h
  rfl

theorem emit_paddingWord (u : List Sym) (p : Nat) :
    emit u (paddingWord p) = (List.replicate p (nearyBlock u 8)).flatten := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change emit u (epsilonShort ++ paddingWord p) = _
    rw [emit_append, show emit u epsilonShort = nearyBlock u 8 from emit_neary_short u 8, ih]
    rfl

theorem emit_paddingRow (u : List Sym) (p s m : Nat) (hp : 0 < p) :
    emit u (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) =
      (List.replicate p (nearyBlock u 8)).flatten ++
      (List.replicate (if m = 0 then s-21*p+1 else s-21*p) u).flatten := by
  by_cases hm : m = 0
  · subst m
    have hn : ∃ xs, paddingWord p = .b :: xs := by
      cases p with
      | zero => omega
      | succ p => exact ⟨_, rfl⟩
    simp only [ite_true, paddingRow]
    change emit u (.b :: ((paddingWord p).drop 1 ++ _)) = _
    rw [show .b :: ((paddingWord p).drop 1 ++
        List.replicate (s-21*p+1) .c) =
        (.b :: (paddingWord p).drop 1) ++
        List.replicate (s-21*p+1) .c from rfl, emit_append,
        emit_restore_head u _ hn, emit_paddingWord]
    simp [emit, List.flatMap_replicate]
  · simp only [hm, ite_false, paddingRow]
    rw [emit_append, emit_paddingWord]
    simp [emit, List.flatMap_replicate]

theorem emit_oneRow (u : List Sym) (s h m : Nat) (app : Nat → List Bool)
    (hmh : m ≠ h) (hw : m = 0 → app m ≠ []) :
    emit u (if m = 0 then .b :: oneRow s h m app else oneRow s h m app) =
      (app m).flatMap (fun v => nearyBlock u (if v then 16 else 12)) ++
      (List.replicate (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) u).flatten := by
  by_cases hm : m = 0
  · subst m
    have hn := shortWord_starts_b (app 0) (hw rfl)
    simp only [ite_true, oneRow, hmh, ite_false]
    change emit u ((.b :: (shortWord (app 0)).drop 1) ++ _) = _
    rw [emit_append, emit_restore_head u _ hn, emit_shortWord]
    simp [emit, List.flatMap_replicate]
  · simp only [hm, ite_false, oneRow, hmh]
    rw [emit_append, emit_shortWord]
    simp [emit, List.flatMap_replicate]

theorem emit_exceptionalRow (u : List Sym) (s h : Nat) :
    emit u (oneRow s h h (fun _ => [])) =
      [.b,.b] ++ (List.replicate (s-2) u).flatten := by
  simpa [oneRow] using repaired_halt_emission u s


/-- The three Table 1 rows read by epsilon, zero and one blocks. -/
theorem epsilon_block_samples (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s) :
    ∀ k, k < s + (if m = 0 then 1 else 0) →
      ((nearyBlock (word p s h seed app) 8).drop (phase p m))[k*(20*p)]? =
      (if m = 0 then .b :: paddingRow p s m else paddingRow p s m)[k]? := by
  have hi : 20*p-20*m+4-8 = paddingIndex p m := by unfold paddingIndex; omega
  have hr : (track p s h seed app (20*p-20*m+4-8)).length = s := by
    rw [hi, track_padding p s h m seed app hp hm]
    exact paddingRow_length p s m hp hs
  intro k hk
  have hx := block_sample_index p s h m 8 k seed app hp hm (by omega) (by omega) hr hk
  simpa [hi, track_padding p s h m seed app hp hm] using hx

theorem zero_block_samples (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s) :
    ∀ k, k < s + (if m = 0 then 1 else 0) →
      ((nearyBlock (word p s h seed app) 12).drop (phase p m))[k*(20*p)]? =
      (if m = 0 then .b :: paddingRow p s m else paddingRow p s m)[k]? := by
  have hi : 20*p-20*m+4-12 = zeroIndex p m := by unfold zeroIndex; omega
  have hr : (track p s h seed app (20*p-20*m+4-12)).length = s := by
    rw [hi, track_zero p s h m seed app hp hm]
    exact paddingRow_length p s m hp hs
  intro k hk
  have hx := block_sample_index p s h m 12 k seed app hp hm (by omega) (by omega) hr hk
  simpa [hi, track_zero p s h m seed app hp hm] using hx

theorem one_block_samples (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) (hs : 2 ≤ s) (hbound : 21*(app m).length ≤ s)
    (hwrap : m = 0 → m ≠ h → app m ≠ []) :
    ∀ k, k < s + (if m = 0 then 1 else 0) →
      ((nearyBlock (word p s h seed app) 16).drop (phase p m))[k*(20*p)]? =
      (if m = 0 then .b :: oneRow s h m app else oneRow s h m app)[k]? := by
  have hi : 20*p-20*m+4-16 = oneIndex p m := by unfold oneIndex; omega
  have hr : (track p s h seed app (20*p-20*m+4-16)).length = s := by
    rw [hi, track_one p s h m seed app hp hm]
    exact oneRow_length s h m app hs hbound hwrap
  intro k hk
  have hx := block_sample_index p s h m 16 k seed app hp hm (by omega) (by omega) hr hk
  simpa [hi, track_one p s h m seed app hp hm] using hx

theorem padding_emission_pending (u : List Sym) (p s m : Nat) (hp : 0 < p) :
    emit u (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) =
      pendingWord u p (.padding :: List.replicate (if m = 0 then s-21*p+1 else s-21*p) .neutral) := by
  rw [emit_paddingRow u p s m hp]
  simp [pendingWord, unitWord, List.flatMap_replicate]

theorem one_emission_pending (u : List Sym) (p s h m : Nat) (app : Nat → List Bool)
    (hmh : m ≠ h) (hw : m = 0 → app m ≠ []) :
    emit u (if m = 0 then .b :: oneRow s h m app else oneRow s h m app) =
      pendingWord u p ((app m).map Pending.bit ++
        List.replicate (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) Pending.neutral) := by
  rw [emit_oneRow u s h m app hmh hw]
  simp [pendingWord, unitWord, List.flatMap_replicate, List.flatMap_map]

/-- The block step in arbitrary queued context, provided a complete old unit survives the spill. -/
theorem ordinary_block_successor (p s h m a : Nat) (seed : List Bool) (app : Nat → List Bool)
    (row : List Sym) (first : Pending) (rest added : List Pending)
    (hp : 0 < p) (hm : m < p) (hs : 20*p+1 ≤ s) (ha : a ≤ 20)
    (hrow : row.length = s + (if m = 0 then 1 else 0))
    (hread : ∀ k, k < s + (if m = 0 then 1 else 0) →
      ((nearyBlock (word p s h seed app) a).drop (phase p m))[k*(20*p)]? = row[k]?)
    (hfirst : phase p ((m+1)%p) < (unitWord (word p s h seed app) p first).length)
    (hout : emit (word p s h seed app) row = pendingWord (word p s h seed app) p added) :
    ∃ final, fifoRun (20*p) (binaryProduction (word p s h seed app))
      (s + (if m = 0 then 1 else 0))
      ((nearyBlock (word p s h seed app) a).drop (phase p m) ++
        pendingWord (word p s h seed app) p (first :: rest)) final ∧
      represents (word p s h seed app) p ((m+1)%p)
        (pendingBits (first :: rest ++ added)) final := by
  have hg := neary_block_geometry p m s a (word p s h seed app) hp hm (by omega) ha
    (word_length p s h seed app)
  have hnon : 1 ≤ (word p s h seed app).length := by
    rw [word_length]
    have ht : 0 < s*(20*p) := Nat.mul_pos (by omega) (by omega)
    omega
  apply ordinary_represented_successor p m (s + (if m = 0 then 1 else 0))
    (word p s h seed app) _ row first rest added hp hm (by split <;> omega)
    hg.1 hg.2.1 hg.2.2 (by split <;> omega) hnon hrow hread hfirst hout

/-- Epsilon or zero block, physically sampled and emitted, with arbitrary old units. -/
theorem padding_block_successor (p s h m a : Nat) (seed : List Bool) (app : Nat → List Bool)
    (first : Pending) (rest : List Pending)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s) (ha : a = 8 ∨ a = 12)
    (hfirst : phase p ((m+1)%p) < (unitWord (word p s h seed app) p first).length) :
    ∃ final, fifoRun (20*p) (binaryProduction (word p s h seed app))
      (s + (if m = 0 then 1 else 0))
      ((nearyBlock (word p s h seed app) a).drop (phase p m) ++
        pendingWord (word p s h seed app) p (first :: rest)) final ∧
      represents (word p s h seed app) p ((m+1)%p)
        (pendingBits (first :: rest ++ (.padding :: List.replicate
          (if m = 0 then s-21*p+1 else s-21*p) .neutral))) final := by
  apply ordinary_block_successor p s h m a seed app
    (if m = 0 then .b :: paddingRow p s m else paddingRow p s m)
    first rest (.padding :: List.replicate (if m = 0 then s-21*p+1 else s-21*p) .neutral)
    hp hm (by omega) (by rcases ha with rfl | rfl <;> omega)
  · have hl := paddingRow_length p s m hp hs
    split <;> simp [hl]
  · rcases ha with rfl | rfl
    · exact epsilon_block_samples p s h m seed app hp hm hs
    · exact zero_block_samples p s h m seed app hp hm hs
  · exact hfirst
  · exact padding_emission_pending _ _ _ _ hp

theorem one_block_successor (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (first : Pending) (rest : List Pending)
    (hp : 0 < p) (hm : m < p) (hs : 20*p+1 ≤ s)
    (hbound : 21*(app m).length ≤ s) (hmh : m ≠ h) (hwrap : m = 0 → app m ≠ [])
    (hfirst : phase p ((m+1)%p) < (unitWord (word p s h seed app) p first).length) :
    ∃ final, fifoRun (20*p) (binaryProduction (word p s h seed app))
      (s + (if m = 0 then 1 else 0))
      ((nearyBlock (word p s h seed app) 16).drop (phase p m) ++
        pendingWord (word p s h seed app) p (first :: rest)) final ∧
      represents (word p s h seed app) p ((m+1)%p)
        (pendingBits (first :: rest ++ ((app m).map Pending.bit ++ List.replicate
          (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) Pending.neutral))) final := by
  apply ordinary_block_successor p s h m 16 seed app
    (if m = 0 then .b :: oneRow s h m app else oneRow s h m app)
    first rest ((app m).map Pending.bit ++ List.replicate
      (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) Pending.neutral)
    hp hm hs (by omega)
  · have hl := oneRow_length s h m app (by omega) hbound (by intro hz _; exact hwrap hz)
    split <;> simp [hl]
  · exact one_block_samples p s h m seed app hp hm (by omega) hbound (by intro hz _; exact hwrap hz)
  · exact hfirst
  · exact one_emission_pending _ _ _ _ _ _ hmh hwrap

/-- Crossing with an arbitrary suffix, including an empty suffix. -/
theorem ordinary_sampled_suffix (p m count spill : Nat) (u obj old row out : List Sym)
    (hp : 0 < p) (hm : m < p) (hcount : 0 < count)
    (hlo : (count-1)*(20*p) < obj.length)
    (hhi : obj.length ≤ count*(20*p))
    (halign : count*(20*p) = obj.length+spill)
    (hcapacity : 20*p-1 ≤ count-1)
    (hnonempty : 1 ≤ u.length)
    (hrow : row.length = count)
    (hsample : ∀ k, k < count → obj[k*(20*p)]? = row[k]?)
    (hout : emit u row = out) :
    fifoRun (20*p) (binaryProduction u) count (obj ++ old)
      ((old ++ out).drop spill) ∧
    (phase p ((m+1)%p)+20) % (20*p) = phase p m := by
  have ncount : count-1+1 = count := Nat.sub_add_cancel hcount
  obtain ⟨cs, a, rest, hcs, hword, hsize, hshort, hheads, hlast⟩ :=
    physical_chunks (20*p) (count-1) obj (by omega) hlo (by simpa [ncount] using hhi)
  have hchunklen : ∀ cs : List (Sym × List Sym),
      (∀ x ∈ cs, (chunk x).length = 20*p) →
      (chunkWord cs).length = cs.length*(20*p) := by
    intro cs hs
    induction cs with
    | nil => simp [chunkWord]
    | cons x xs ih =>
      have hx := hs x (by simp)
      have ht : ∀ y ∈ xs, (chunk y).length = 20*p := by
        intro y hy; exact hs y (by simp [hy])
      change (chunk x ++ chunkWord xs).length = (xs.length+1)*(20*p)
      rw [List.length_append, hx, ih ht, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hs : 20*p - (a :: rest).length = spill := by
    have hw := congrArg List.length hword
    simp only [List.length_append] at hw
    rw [hchunklen cs hsize, hcs] at hw
    have ha : ((count-1)+1)*(20*p) = obj.length+spill := by simpa [ncount] using halign
    rw [Nat.add_mul, Nat.one_mul] at ha
    omega
  have hsample' : cs.map Prod.fst ++ [a] = row := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < cs.length
    · rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map,
        hheads k (by omega), hsample k (by omega)]
    · by_cases he : k = cs.length
      · subst k
        rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
        simp only [List.getElem?_cons_zero]
        rw [hlast, hsample _ (by omega), ← hcs]
      · have hn : cs.length+1 ≤ k := by omega
        rw [List.getElem?_eq_none (by simp [hn]), List.getElem?_eq_none (by omega)]
  have hemit : chunkOutput (binaryProduction u) cs ++ binaryProduction u a = out := by
    rw [← hout, emit, ← hsample']
    simp [chunkOutput, List.flatMap_append, List.flatMap_map, binaryProduction]
  have hnon : ∀ a, 1 ≤ (binaryProduction u a).length := by
    intro a; cases a <;> simp [binaryProduction, hnonempty]
  have hr := fifo_self_funded (20*p) (binaryProduction u) cs a rest old
    hsize hshort (by omega) hnon
  rw [hcs, ncount, hs] at hr
  have heq : (old ++ chunkOutput (binaryProduction u) cs).drop spill ++ binaryProduction u a =
      (old ++ out).drop spill := by
    have hl := fifo_output_lower (binaryProduction u) cs hnon
    have hb : spill ≤ (old ++ chunkOutput (binaryProduction u) cs).length := by
      simp only [List.length_append]; have : spill ≤ 20*p-1 := by
        have ht : 1 ≤ (a :: rest).length := by simp
        omega
      omega
    rw [← hemit, ← List.append_assoc, List.drop_append (l₁ := old ++ chunkOutput (binaryProduction u) cs), Nat.sub_eq_zero_of_le hb]
    simp
  rw [heq] at hr
  constructor
  · simpa only [← List.append_assoc, hword] using hr
  · exact phase_advance p m hp hm

/-- Exact block traversal with no restriction on the old suffix, even when empty. -/
theorem physical_block_suffix (p s h m a : Nat) (seed : List Bool) (app : Nat → List Bool)
    (row old out : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 20*p+1 ≤ s) (ha : a ≤ 20)
    (hrow : row.length = s + (if m = 0 then 1 else 0))
    (hread : ∀ k, k < s + (if m = 0 then 1 else 0) →
      ((nearyBlock (word p s h seed app) a).drop (phase p m))[k*(20*p)]? = row[k]?)
    (hout : emit (word p s h seed app) row = out) :
    fifoRun (20*p) (binaryProduction (word p s h seed app))
      (s + (if m = 0 then 1 else 0))
      ((nearyBlock (word p s h seed app) a).drop (phase p m) ++ old)
      ((old ++ out).drop (phase p ((m+1)%p))) := by
  have hg := neary_block_geometry p m s a (word p s h seed app) hp hm (by omega) ha
    (word_length p s h seed app)
  have hnon : 1 ≤ (word p s h seed app).length := by
    rw [word_length]
    have ht : 0 < s*(20*p) := Nat.mul_pos (by omega) (by omega)
    omega
  exact (ordinary_sampled_suffix p m (s + (if m = 0 then 1 else 0)) _
    (word p s h seed app) _ old row out hp hm (by split <;> omega)
    hg.1 hg.2.1 hg.2.2 (by split <;> omega) hnon hrow hread hout).1

#print axioms physical_block_suffix

#print axioms ordinary_sampled_suffix

/-- Every complete pending unit is longer than every phase. -/
theorem phase_lt_unit (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (x : Pending) (hp : 0 < p) (hs : 1 ≤ s) :
    phase p m < (unitWord (word p s h seed app) p x).length := by
  let u := word p s h seed app
  have hphase : phase p m < 20*p := Nat.mod_lt _ (by omega)
  have hlen : 20*p ≤ u.length := by
    rw [show u = word p s h seed app from rfl, word_length]
    simpa using Nat.mul_le_mul_right (20*p) hs
  cases x with
  | neutral => simpa [unitWord, u] using Nat.lt_of_lt_of_le hphase hlen
  | bit v =>
    change phase p m < (nearyBlock u (if v then 16 else 12)).length
    rw [nearyBlock_length _ _ (by cases v <;> simp)]
    omega
  | padding =>
    change phase p m < ((List.replicate p (nearyBlock u 8)).flatten).length
    cases p with
    | zero => omega
    | succ p =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append]
      rw [nearyBlock_length _ _ (by omega)]
      omega

/-- The result is represented as soon as either old or emitted complete units exist. -/
theorem represented_after_suffix (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (old added : List Pending) (hp : 0 < p) (hs : 1 ≤ s) (hne : old ++ added ≠ []) :
    represents (word p s h seed app) p m (pendingBits (old ++ added))
      ((pendingWord (word p s h seed app) p old ++
        pendingWord (word p s h seed app) p added).drop (phase p m)) := by
  obtain ⟨first, rest, he⟩ := List.exists_cons_of_ne_nil hne
  rw [← pendingWord_append, he]
  refine ⟨first, rest, rfl, phase_lt_unit p s h m seed app first hp hs, rfl⟩

theorem block_represented_suffix (p s h m a : Nat) (seed : List Bool) (app : Nat → List Bool)
    (row : List Sym) (old added : List Pending)
    (hp : 0 < p) (hm : m < p) (hs : 20*p+1 ≤ s) (ha : a ≤ 20)
    (hrow : row.length = s + (if m = 0 then 1 else 0))
    (hread : ∀ k, k < s + (if m = 0 then 1 else 0) →
      ((nearyBlock (word p s h seed app) a).drop (phase p m))[k*(20*p)]? = row[k]?)
    (hout : emit (word p s h seed app) row = pendingWord (word p s h seed app) p added)
    (hne : old ++ added ≠ []) :
    ∃ final, fifoRun (20*p) (binaryProduction (word p s h seed app))
      (s + (if m = 0 then 1 else 0))
      ((nearyBlock (word p s h seed app) a).drop (phase p m) ++
        pendingWord (word p s h seed app) p old) final ∧
      represents (word p s h seed app) p ((m+1)%p) (pendingBits (old ++ added)) final := by
  refine ⟨_, physical_block_suffix p s h m a seed app row _ _ hp hm hs ha hrow hread hout, ?_⟩
  exact represented_after_suffix p s h ((m+1)%p) seed app old added hp (by omega) hne

/-- The epsilon and zero step works even when no old pending unit remains. -/
theorem padding_block_any_suffix (p s h m a : Nat) (seed : List Bool) (app : Nat → List Bool)
    (old : List Pending) (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s) (ha : a = 8 ∨ a = 12) :
    ∃ final, fifoRun (20*p) (binaryProduction (word p s h seed app))
      (s + (if m = 0 then 1 else 0))
      ((nearyBlock (word p s h seed app) a).drop (phase p m) ++
        pendingWord (word p s h seed app) p old) final ∧
      represents (word p s h seed app) p ((m+1)%p)
        (pendingBits (old ++ (.padding :: List.replicate
          (if m = 0 then s-21*p+1 else s-21*p) .neutral))) final := by
  apply block_represented_suffix p s h m a seed app
    (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) old
    (.padding :: List.replicate (if m = 0 then s-21*p+1 else s-21*p) .neutral)
    hp hm (by omega) (by rcases ha with rfl | rfl <;> omega)
  · have hl := paddingRow_length p s m hp hs
    split <;> simp [hl]
  · rcases ha with rfl | rfl
    · exact epsilon_block_samples p s h m seed app hp hm hs
    · exact zero_block_samples p s h m seed app hp hm hs
  · exact padding_emission_pending _ _ _ _ hp
  · simp

/-- The 1 step permits empty old remainder; a nonempty resulting unit queue is explicit. -/
theorem one_block_any_suffix (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (old : List Pending) (hp : 0 < p) (hm : m < p) (hs : 20*p+1 ≤ s)
    (hbound : 21*(app m).length ≤ s) (hmh : m ≠ h) (hwrap : m = 0 → app m ≠ [])
    (hne : old ++ ((app m).map Pending.bit ++ List.replicate
      (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) Pending.neutral) ≠ []) :
    ∃ final, fifoRun (20*p) (binaryProduction (word p s h seed app))
      (s + (if m = 0 then 1 else 0))
      ((nearyBlock (word p s h seed app) 16).drop (phase p m) ++
        pendingWord (word p s h seed app) p old) final ∧
      represents (word p s h seed app) p ((m+1)%p)
        (pendingBits (old ++ ((app m).map Pending.bit ++ List.replicate
          (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) Pending.neutral))) final := by
  apply block_represented_suffix p s h m 16 seed app
    (if m = 0 then .b :: oneRow s h m app else oneRow s h m app) old
    ((app m).map Pending.bit ++ List.replicate
      (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) Pending.neutral)
    hp hm hs (by omega)
  · have hl := oneRow_length s h m app (by omega) hbound (by intro hz _; exact hwrap hz)
    split <;> simp [hl]
  · exact one_block_samples p s h m seed app hp hm (by omega) hbound (by intro hz _; exact hwrap hz)
  · exact one_emission_pending _ _ _ _ _ _ hmh hwrap
  · exact hne

#print axioms block_represented_suffix
#print axioms padding_block_any_suffix
#print axioms one_block_any_suffix

#print axioms phase_lt_unit
#print axioms represented_after_suffix

#print axioms padding_block_successor
#print axioms one_block_successor

#print axioms padding_emission_pending
#print axioms one_emission_pending
#print axioms ordinary_block_successor

#print axioms epsilon_block_samples
#print axioms zero_block_samples
#print axioms one_block_samples

theorem neutral_samples (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) :
    ∀ k, k < s → ((word p s h seed app).drop (phase p m))[k*(20*p)]? =
      (List.replicate s Sym.c)[k]? := by
  intro k hk
  have hi := indices p m hp hm
  have he : phase p m = neutralIndex p m := rfl
  rw [List.getElem?_drop, he]
  have hr : (track p s h seed app (neutralIndex p m)).length = s := by
    rw [track_neutral p s h m seed app hp hm]
    simp
  have ht := word_track_sample p s h (neutralIndex p m) k seed app hp hi.1 hk hr
  simpa [Nat.add_comm, track_neutral p s h m seed app hp hm] using ht

theorem neutral_emission (u : List Sym) (s : Nat) :
    emit u (List.replicate s .c) = (List.replicate s u).flatten := by
  simp [emit, List.flatMap_replicate]


theorem neutral_traversal (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hm : m < p) (hs : 20*p ≤ s) :
    fifoRun (20*p) (binaryProduction (word p s h seed app)) s
      ((word p s h seed app).drop (phase p m))
      (((List.replicate s (word p s h seed app)).flatten).drop (phase p m)) := by
  let u := word p s h seed app
  have hu : u.length = s*(20*p) := word_length p s h seed app
  have hphase : phase p m < 20*p := by
    exact Nat.mod_lt _ (by omega)
  have hmul : (s-1)*(20*p) + 20*p = s*(20*p) := by
    have he := congrArg (fun x => x*(20*p)) (Nat.sub_add_cancel (show 1 ≤ s by omega))
    simpa [Nat.add_mul] using he
  have hlen : (u.drop (phase p m)).length = s*(20*p)-phase p m := by simp [hu]
  have hnon : ∀ a, 1 ≤ (binaryProduction u a).length := by
    intro a
    cases a <;> simp [binaryProduction, hu]
    have hm : 0 < s*(20*p) := Nat.mul_pos (by omega) (by omega)
    omega
  have hs1 : s-1+1 = s := Nat.sub_add_cancel (by omega)
  have hr := sampled_self_funded (20*p) (s-1) (phase p m) (binaryProduction u)
    (u.drop (phase p m)) (List.replicate s .c) (by omega)
    (by rw [hlen]; omega) (by rw [hlen, hs1]; omega)
    (by rw [hlen, hs1]; omega) (by omega) hnon (by simp [hs1])
    (by simpa [u, Nat.sub_add_cancel (show 1 ≤ s by omega)] using
      neutral_samples p s h m seed app hp hm)
  have hemit : (List.replicate s Sym.c).flatMap (binaryProduction u) =
      (List.replicate s u).flatten := by
    simp [binaryProduction, List.flatMap_replicate]
  simpa [Nat.sub_add_cancel (show 1 ≤ s by omega), hemit, u] using hr


/-- A neutral U traversal in an arbitrary FIFO context, even an empty one. -/
theorem neutral_suffix (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (old : List Sym) (hp : 0 < p) (hm : m < p) (hs : 20*p ≤ s) :
    fifoRun (20*p) (binaryProduction (word p s h seed app)) s
      ((word p s h seed app).drop (phase p m) ++ old)
      ((old ++ (List.replicate s (word p s h seed app)).flatten).drop (phase p m)) := by
  let u := word p s h seed app
  have hu : u.length = s*(20*p) := word_length p s h seed app
  have hphase : phase p m < 20*p := Nat.mod_lt _ (by omega)
  have hmul : (s-1)*(20*p) + 20*p = s*(20*p) := by
    have he := congrArg (fun x => x*(20*p)) (Nat.sub_add_cancel (show 1 ≤ s by omega))
    simpa [Nat.add_mul] using he
  have hle : 20*p ≤ s*(20*p) := by
    simpa using Nat.mul_le_mul_right (20*p) (show 1 ≤ s by omega)
  have hnon : 1 ≤ u.length := by rw [hu]; omega
  have hgeom : (s-1)*(20*p) < (u.drop (phase p m)).length ∧
      (u.drop (phase p m)).length ≤ s*(20*p) ∧
      s*(20*p) = (u.drop (phase p m)).length + phase p m := by
    simp only [List.length_drop, hu]; omega
  have h := ordinary_sampled_suffix p m s (phase p m) u (u.drop (phase p m)) old
    (List.replicate s .c) ((List.replicate s u).flatten)
    hp hm (by omega) hgeom.1 hgeom.2.1 hgeom.2.2 (by omega) hnon (by simp)
    (by simpa [u] using neutral_samples p s h m seed app hp hm) (neutral_emission u s)
  exact h.1

/-- Iterated neutral traversals, with the exact FIFO order and phase retained. -/
theorem neutral_suffix_iterate (p s h m n : Nat) (seed : List Bool) (app : Nat → List Bool)
    (old : List Sym) (hp : 0 < p) (hm : m < p) (hs : 20*p ≤ s) :
    fifoRun (20*p) (binaryProduction (word p s h seed app)) (n*s)
      (((List.replicate n (word p s h seed app)).flatten ++ old).drop (phase p m))
      ((old ++ (List.replicate (n*s) (word p s h seed app)).flatten).drop (phase p m)) := by
  let u := word p s h seed app
  have hu : phase p m ≤ u.length := by
    have hp' : phase p m < 20*p := Nat.mod_lt _ (by omega)
    rw [show u = word p s h seed app from rfl, word_length]
    have hh : 20*p ≤ s*(20*p) := by
      simpa using Nat.mul_le_mul_right (20*p) (show 1 ≤ s by omega)
    omega
  induction n generalizing old with
  | zero => simp [fifoRun.zero]
  | succ n ih =>
    have hfirst := neutral_suffix p s h m seed app ((List.replicate n u).flatten ++ old) hp hm hs
    have hrun := ih (old ++ (List.replicate s u).flatten)
    simp only [← List.append_assoc] at hrun
    have hboth := fifoRun_append (20*p) (binaryProduction u) hfirst hrun
    have hcat : (List.replicate s u).flatten ++ (List.replicate (n*s) u).flatten =
        (List.replicate ((n+1)*s) u).flatten := by
      have hrepl : ∀ x y : Nat, List.replicate x u ++ List.replicate y u = List.replicate (x+y) u := by
        intro x y
        induction x with
        | zero => simp
        | succ x ih => simp [List.replicate_succ, ih, Nat.succ_add]
      rw [← List.flatten_append, hrepl]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hstart : ((List.replicate (n+1) u).flatten ++ old).drop (phase p m) =
        u.drop (phase p m) ++ ((List.replicate n u).flatten ++ old) := by
      simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, List.drop_append,
        Nat.sub_eq_zero_of_le hu, Nat.zero_sub, List.drop_zero]
    have hmid : (((List.replicate n u).flatten ++ old) ++ (List.replicate s u).flatten).drop (phase p m) =
        ((List.replicate n u).flatten ++ (old ++ (List.replicate s u).flatten)).drop (phase p m) := by
      simp [List.append_assoc]
    have hend : ((old ++ (List.replicate s u).flatten) ++ (List.replicate (n*s) u).flatten).drop (phase p m) =
        (old ++ (List.replicate ((n+1)*s) u).flatten).drop (phase p m) := by
      rw [List.append_assoc, hcat]
    rw [hend] at hboth
    simpa [hstart, Nat.succ_mul, Nat.add_comm, u] using hboth

#print axioms neutral_suffix_iterate

#print axioms neutral_suffix

theorem startup_completion (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 20*p+1 ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4) :
    ∃ tail, fifoRun (20*p) (binaryProduction (word p s h seed app)) s
      ((word p s h seed app).drop (20*p))
      ((word p s h seed app).drop 4 ++ tail ++ [.b]) := by
  let u := word p s h seed app
  let t := s+4-(21*seed.length+20*p)
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hu : 4 ≤ u.length := by
    rw [show u = word p s h seed app from rfl, word_length]
    have hmul : 20*p ≤ s*(20*p) := by
      simpa using Nat.mul_le_mul_right (20*p) (show 1 ≤ s by omega)
    omega
  have hr := startup_exact p s h seed app hp hs hseed (by omega)
  change fifoRun (20*p) (binaryProduction u) (s-1) (u.drop (20*p))
    (List.replicate (20*p-4) .b ++ (List.replicate t u).flatten ++
      (seed.flatMap (fun v => nearyBlock u (if v then 16 else 12))).dropLast) at hr
  rw [hn, List.replicate_succ, List.flatten_cons] at hr
  let tail := (List.replicate n u).flatten ++
      (seed.flatMap (fun v => nearyBlock u (if v then 16 else 12))).dropLast
  have step := initial_completion_b (20*p) u tail (by omega) hu
  have one : fifoRun (20*p) (binaryProduction u) 1
      (List.replicate (20*p-4) .b ++ u ++ tail) (u.drop 4 ++ tail ++ [.b]) :=
    fifoRun.cons step (fifoRun.zero _)
  refine ⟨tail, ?_⟩
  have hr' : fifoRun (20*p) (binaryProduction u) (s-1)
      (u.drop (20*p)) (List.replicate (20*p-4) .b ++ u ++ tail) := by
    simpa [tail, List.append_assoc] using hr
  have all := fifoRun_append (20*p) (binaryProduction u) hr' one
  simpa [Nat.sub_add_cancel (show 1 ≤ s by omega)] using all

/-- Startup reaches the exact uncut seed blocks followed by neutral padding, at phase 4. -/
theorem startup_seed_exact (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 20*p+1 ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4) :
    let u := word p s h seed app
    let t := s+4-(21*seed.length+20*p)
    fifoRun (20*p) (binaryProduction u) (s + t*s)
      (u.drop (20*p))
      ((seed.flatMap (fun v => nearyBlock u (if v then 16 else 12)) ++
        (List.replicate (t*s) u).flatten).drop 4) := by
  dsimp only
  let u := word p s h seed app
  let t := s+4-(21*seed.length+20*p)
  let blocks := seed.flatMap (fun v => nearyBlock u (if v then 16 else 12))
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hu : 4 ≤ u.length := by
    rw [show u = word p s h seed app from rfl, word_length]
    have hmul : 20*p ≤ s*(20*p) := by
      simpa using Nat.mul_le_mul_right (20*p) (show 1 ≤ s by omega)
    omega
  have hends : ∃ xs, blocks = xs ++ [.b] := by
    obtain ⟨xs, hxs⟩ := shortWord_ends_b seed hseed
    have he := emit_shortWord u seed
    rw [hxs, emit_append] at he
    refine ⟨emit u xs, ?_⟩
    simpa [blocks, emit, binaryProduction] using he.symm
  have hrestore : blocks.dropLast ++ [.b] = blocks := by
    obtain ⟨xs, hxs⟩ := hends
    rw [hxs, List.dropLast_concat]
  have hr := startup_exact p s h seed app hp hs hseed (by omega)
  change fifoRun (20*p) (binaryProduction u) (s-1) (u.drop (20*p))
    (List.replicate (20*p-4) .b ++ (List.replicate t u).flatten ++ blocks.dropLast) at hr
  rw [hn, List.replicate_succ, List.flatten_cons] at hr
  let tail := (List.replicate n u).flatten ++ blocks.dropLast
  have one : fifoRun (20*p) (binaryProduction u) 1
      (List.replicate (20*p-4) .b ++ u ++ tail) (u.drop 4 ++ tail ++ [.b]) :=
    fifoRun.cons (initial_completion_b (20*p) u tail (by omega) hu) (fifoRun.zero _)
  have hr' : fifoRun (20*p) (binaryProduction u) (s-1)
      (u.drop (20*p)) (List.replicate (20*p-4) .b ++ u ++ tail) := by
    simpa [tail, List.append_assoc] using hr
  have first := fifoRun_append (20*p) (binaryProduction u) hr' one
  have hrinit : fifoRun (20*p) (binaryProduction u) s (u.drop (20*p))
      (((List.replicate t u).flatten ++ blocks).drop 4) := by
    rw [hn, List.replicate_succ, List.flatten_cons, List.append_assoc, List.drop_append,
      Nat.sub_eq_zero_of_le hu, List.drop_zero]
    simpa [tail, List.append_assoc, hrestore, Nat.sub_add_cancel (show 1 ≤ s by omega)] using first
  have last := neutral_suffix_iterate p s h 0 t seed app blocks hp (by omega) (by omega)
  rw [phase_zero p hp] at last
  exact fifoRun_append (20*p) (binaryProduction u) hrinit last

/-- The exact startup endpoint is the pending-bit seed followed by neutral units. -/
theorem startup_represents (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 20*p+1 ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4) :
    ∃ final, fifoRun (20*p) (binaryProduction (word p s h seed app))
      (s + (s+4-(21*seed.length+20*p))*s)
      ((word p s h seed app).drop (20*p)) final ∧
      represents (word p s h seed app) p 0 seed final := by
  let u := word p s h seed app
  let t := s+4-(21*seed.length+20*p)
  let units := seed.map Pending.bit ++ List.replicate (t*s) Pending.neutral
  have he : pendingWord u p units =
      seed.flatMap (fun v => nearyBlock u (if v then 16 else 12)) ++
        (List.replicate (t*s) u).flatten := by
    simp [units, pendingWord, unitWord, List.flatMap_append, List.flatMap_map, List.flatMap_replicate]
  have hb : pendingBits units = seed := by
    simp [units, pendingBits, List.flatMap_append, List.flatMap_map, List.flatMap_replicate]
  cases seed with
  | nil => contradiction
  | cons v vs =>
    have hu : 4 < (unitWord u p (.bit v)).length := by
      change 4 < (nearyBlock u (if v then 16 else 12)).length
      rw [nearyBlock_length _ _ (by cases v <;> simp)]
      omega
    refine ⟨(pendingWord u p units).drop 4, ?_, ?_⟩
    · have hr := startup_seed_exact p s h (v :: vs) app hp hs hseed hsize
      change fifoRun (20*p) (binaryProduction u) (s+t*s) (u.drop (20*p)) _ at hr
      rw [he]
      exact hr
    · refine ⟨.bit v, (vs.map Pending.bit ++ List.replicate (t*s) .neutral), ?_, ?_, ?_⟩
      · simpa [units] using hb
      · simpa [phase_zero p hp] using hu
      · simp [units, phase_zero p hp, u]

/-- Atomic objects expose the individual epsilon blocks inside a padding unit. -/
inductive Atom where
  | neutral | epsilon | bit (v : Bool)
  deriving DecidableEq, Repr

def atomWord (u : List Sym) : Atom → List Sym
  | .neutral => u
  | .epsilon => nearyBlock u 8
  | .bit v => nearyBlock u (if v then 16 else 12)

def atomQueue (u : List Sym) (xs : List Atom) : List Sym := xs.flatMap (atomWord u)

def atomBits (xs : List Atom) : List Bool := xs.flatMap fun x =>
  match x with | .bit v => [v] | _ => []

def atomRepresents (u : List Sym) (p m : Nat) (xs : List Atom) (w : List Sym) : Prop :=
  xs ≠ [] ∧ w = (atomQueue u xs).drop (phase p m)

/-- A neutral item leaves the cyclic index unchanged; each other item advances it. -/
inductive AtomStep (p s h : Nat) (app : Nat → List Bool) : Nat → List Atom → Nat → List Atom → Prop where
  | neutral (m rest) : AtomStep p s h app m (.neutral :: rest) m
      (rest ++ List.replicate s .neutral)
  | epsilon (m rest) : AtomStep p s h app m (.epsilon :: rest) ((m+1)%p)
      (rest ++ (List.replicate p .epsilon ++ List.replicate
        (if m = 0 then s-21*p+1 else s-21*p) .neutral))
  | zero (m rest) : AtomStep p s h app m (.bit false :: rest) ((m+1)%p)
      (rest ++ (List.replicate p .epsilon ++ List.replicate
        (if m = 0 then s-21*p+1 else s-21*p) .neutral))
  | one (m rest) (hmh : m ≠ h) : AtomStep p s h app m (.bit true :: rest) ((m+1)%p)
      (rest ++ ((app m).map Atom.bit ++ List.replicate
        (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral))

theorem atomQueue_append (u : List Sym) (xs ys : List Atom) :
    atomQueue u (xs ++ ys) = atomQueue u xs ++ atomQueue u ys := by
  simp [atomQueue, List.flatMap_append]

theorem atom_emit_padding (u : List Sym) (p s m : Nat) (hp : 0 < p) :
    emit u (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) =
      atomQueue u (List.replicate p .epsilon ++ List.replicate
        (if m = 0 then s-21*p+1 else s-21*p) .neutral) := by
  rw [emit_paddingRow u p s m hp]
  simp [atomQueue, atomWord, List.flatMap_append, List.flatMap_replicate]

theorem atom_emit_one (u : List Sym) (s h m : Nat) (app : Nat → List Bool)
    (hmh : m ≠ h) (hw : m = 0 → app m ≠ []) :
    emit u (if m = 0 then .b :: oneRow s h m app else oneRow s h m app) =
      atomQueue u ((app m).map Atom.bit ++ List.replicate
        (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral) := by
  rw [emit_oneRow u s h m app hmh hw]
  simp [atomQueue, atomWord, List.flatMap_append, List.flatMap_map, List.flatMap_replicate]

theorem atom_length (p s h m : Nat) (seed : List Bool) (app : Nat → List Bool)
    (x : Atom) (hp : 0 < p) (hs : 1 ≤ s) :
    phase p m < (atomWord (word p s h seed app) x).length := by
  cases x with
  | neutral => exact phase_lt_unit p s h m seed app .neutral hp hs
  | epsilon =>
    have hphase : phase p m < 20*p := Nat.mod_lt _ (by omega)
    have hlen : 20*p ≤ (word p s h seed app).length := by
      rw [word_length]; simpa using Nat.mul_le_mul_right (20*p) hs
    change phase p m < (nearyBlock (word p s h seed app) 8).length
    rw [nearyBlock_length _ _ (by omega)]
    omega
  | bit v => exact phase_lt_unit p s h m seed app (.bit v) hp hs

/-- One actual FIFO traversal for each ordinary atomic scheduling step. -/
theorem atom_step_physical (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (m m' : Nat) (xs ys : List Atom) (w : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ [])
    (hrep : atomRepresents (word p s h seed app) p m xs w)
    (hstep : AtomStep p s h app m xs m' ys) :
    ∃ n final, 0 < n ∧ fifoRun (20*p) (binaryProduction (word p s h seed app)) n w final ∧
      final = (atomQueue (word p s h seed app) ys).drop (phase p m') := by
  let u := word p s h seed app
  have hall : ∀ x : Atom, phase p m ≤ (atomWord u x).length := by
    intro x; exact Nat.le_of_lt (atom_length p s h m seed app x hp (by omega))
  rcases hrep with ⟨_, hw⟩
  cases hstep with
  | neutral rest =>
    have hsuf := neutral_suffix p s h m seed app (atomQueue u rest) hp hm (by omega)
    refine ⟨s, (atomQueue u rest ++ (List.replicate s u).flatten).drop (phase p m), by omega, ?_, ?_⟩
    · simpa [hw, atomQueue, atomWord, List.flatMap_cons, List.drop_append,
        Nat.sub_eq_zero_of_le (show phase p m ≤ (word p s h seed app).length from hall .neutral), List.drop_zero, u] using hsuf
    · simp [atomQueue, atomWord, List.flatMap_append, List.flatMap_replicate, u]
  | epsilon rest =>
    have hlen : (if m = 0 then .b :: paddingRow p s m else paddingRow p s m).length =
        s + (if m = 0 then 1 else 0) := by
      have hh := paddingRow_length p s m hp hs
      split <;> simp [hh]
    have hr := physical_block_suffix p s h m 8 seed app
      (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) (atomQueue u rest)
      (atomQueue u (List.replicate p .epsilon ++ List.replicate
        (if m = 0 then s-21*p+1 else s-21*p) .neutral)) hp hm (by omega) (by omega) hlen
      (epsilon_block_samples p s h m seed app hp hm hs) (atom_emit_padding u p s m hp)
    refine ⟨s + (if m = 0 then 1 else 0), (atomQueue u rest ++ atomQueue u (List.replicate p .epsilon ++ List.replicate (if m = 0 then s-21*p+1 else s-21*p) .neutral)).drop (phase p ((m+1)%p)), by split <;> omega, ?_, ?_⟩
    · simpa [hw, atomQueue, atomWord, List.flatMap_cons, List.drop_append,
        Nat.sub_eq_zero_of_le (show phase p m ≤ (nearyBlock (word p s h seed app) 8).length from hall .epsilon), List.drop_zero, u] using hr
    · simp [atomQueue_append, u]
  | zero rest =>
    have hlen : (if m = 0 then .b :: paddingRow p s m else paddingRow p s m).length =
        s + (if m = 0 then 1 else 0) := by
      have hh := paddingRow_length p s m hp hs
      split <;> simp [hh]
    have hr := physical_block_suffix p s h m 12 seed app
      (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) (atomQueue u rest)
      (atomQueue u (List.replicate p .epsilon ++ List.replicate
        (if m = 0 then s-21*p+1 else s-21*p) .neutral)) hp hm (by omega) (by omega) hlen
      (zero_block_samples p s h m seed app hp hm hs) (atom_emit_padding u p s m hp)
    refine ⟨s + (if m = 0 then 1 else 0), (atomQueue u rest ++ atomQueue u (List.replicate p .epsilon ++ List.replicate (if m = 0 then s-21*p+1 else s-21*p) .neutral)).drop (phase p ((m+1)%p)), by split <;> omega, ?_, ?_⟩
    · simpa [hw, atomQueue, atomWord, List.flatMap_cons, List.drop_append,
        Nat.sub_eq_zero_of_le (show phase p m ≤ (nearyBlock (word p s h seed app) 12).length from hall (.bit false)), List.drop_zero, u] using hr
    · simp [atomQueue_append, u]
  | one rest hmh =>
    have hwrap : m = 0 → app m ≠ [] := by intro he; simpa [he] using hzero
    have hlen : (if m = 0 then .b :: oneRow s h m app else oneRow s h m app).length =
        s + (if m = 0 then 1 else 0) := by
      have hh := oneRow_length s h m app (by omega) (hbound m) (by intro hz _; exact hwrap hz)
      split <;> simp [hh]
    have hr := physical_block_suffix p s h m 16 seed app
      (if m = 0 then .b :: oneRow s h m app else oneRow s h m app) (atomQueue u rest)
      (atomQueue u ((app m).map Atom.bit ++ List.replicate
        (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral))
      hp hm (by omega) (by omega) hlen
      (one_block_samples p s h m seed app hp hm (by omega) (hbound m) (by intro hz _; exact hwrap hz))
      (atom_emit_one u s h m app hmh hwrap)
    refine ⟨s + (if m = 0 then 1 else 0), (atomQueue u rest ++ atomQueue u ((app m).map Atom.bit ++ List.replicate (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral)).drop (phase p ((m+1)%p)), by split <;> omega, ?_, ?_⟩
    · simpa [hw, atomQueue, atomWord, List.flatMap_cons, List.drop_append,
        Nat.sub_eq_zero_of_le (show phase p m ≤ (nearyBlock (word p s h seed app) 16).length from hall (.bit true)), List.drop_zero, u] using hr
    · simp [atomQueue_append, u]

theorem atom_step_bounds (p s h : Nat) (app : Nat → List Bool) (m m' : Nat)
    (xs ys : List Atom) (hp : 0 < p) (hm : m < p)
    (hstep : AtomStep p s h app m xs m' ys) : m' < p := by
  cases hstep <;> first | exact hm | exact Nat.mod_lt _ hp

theorem atom_step_nonempty (p s h : Nat) (app : Nat → List Bool) (m m' : Nat)
    (xs ys : List Atom) (hp : 0 < p) (hs : 21*p ≤ s)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ [])
    (hstep : AtomStep p s h app m xs m' ys) : ys ≠ [] := by
  cases hstep with
  | neutral rest => simp; omega
  | epsilon rest =>
    have hh : List.replicate p Atom.epsilon ≠ [] := by simp; omega
    simp [hh]
  | zero rest =>
    have hh : List.replicate p Atom.epsilon ≠ [] := by simp; omega
    simp [hh]
  | one rest hmh =>
    by_cases ha : app m = []
    · have hm : m ≠ 0 := by intro he; apply hzero; simpa [he] using ha
      have ht : 0 < s-21*(app m).length := by simp [ha]; omega
      have hh : List.replicate (s-21*(app m).length) Atom.neutral ≠ [] := by simp; omega
      simp [ha, hm]
      omega
    · simp [ha]

inductive AtomRun (p s h : Nat) (app : Nat → List Bool) : Nat → Nat → List Atom → Nat → List Atom → Prop where
  | zero (m xs) : AtomRun p s h app 0 m xs m xs
  | cons {n m m' m'' xs ys zs} : AtomStep p s h app m xs m' ys →
      AtomRun p s h app n m' ys m'' zs → AtomRun p s h app (n+1) m xs m'' zs

/-- Any finite ordinary atomic run has an actual physical FIFO execution. -/
theorem atom_run_physical (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (n m m' : Nat) (xs ys : List Atom) (w : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ [])
    (hrep : atomRepresents (word p s h seed app) p m xs w)
    (hrun : AtomRun p s h app n m xs m' ys) :
    ∃ steps final, fifoRun (20*p) (binaryProduction (word p s h seed app)) steps w final ∧
      atomRepresents (word p s h seed app) p m' ys final := by
  induction hrun generalizing w with
  | zero => exact ⟨0, w, fifoRun.zero _, hrep⟩
  | @cons n m m1 m2 xs ys zs hstep htail ih =>
    obtain ⟨k, mid, _, hphysical, hmid⟩ := atom_step_physical p s h seed app m m1 xs ys w
      hp hm hs hbound hzero hrep hstep
    have hnext : atomRepresents (word p s h seed app) p m1 ys mid :=
      ⟨atom_step_nonempty p s h app m m1 xs ys hp hs hbound hzero hstep, hmid⟩
    obtain ⟨j, final, hrun, hfinal⟩ := ih mid (atom_step_bounds p s h app m m1 xs ys hp hm hstep) hnext
    exact ⟨k+j, final, fifoRun_append (20*p) (binaryProduction (word p s h seed app)) hphysical hrun, hfinal⟩

/-- The initialization theorem supplies the atomic scheduler's exact starting queue. -/
theorem startup_atom_queue (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 20*p+1 ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4) :
    let u := word p s h seed app
    let t := s+4-(21*seed.length+20*p)
    let xs := seed.map Atom.bit ++ List.replicate (t*s) Atom.neutral
    fifoRun (20*p) (binaryProduction u) (s+t*s) (u.drop (20*p))
      ((atomQueue u xs).drop (phase p 0)) ∧ atomBits xs = seed ∧ xs ≠ [] := by
  dsimp only
  let u := word p s h seed app
  let t := s+4-(21*seed.length+20*p)
  have he : atomQueue u (seed.map Atom.bit ++ List.replicate (t*s) Atom.neutral) =
      seed.flatMap (fun v => nearyBlock u (if v then 16 else 12)) ++
      (List.replicate (t*s) u).flatten := by
    simp [atomQueue, atomWord, List.flatMap_append, List.flatMap_map, List.flatMap_replicate]
  constructor
  · rw [he, phase_zero p hp]
    exact startup_seed_exact p s h seed app hp hs hseed hsize
  · constructor
    · simp [atomBits, List.flatMap_append, List.flatMap_map, List.flatMap_replicate]
    · simp [hseed]

/-- Startup and any finite ordinary scheduler run compose into one FIFO run. -/
theorem startup_then_atom_run (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (n m : Nat) (ys : List Atom) (hp : 0 < p) (hs : 21*p ≤ s)
    (hseed : seed ≠ []) (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ [])
    (hrun : AtomRun p s h app n 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral) m ys) :
    ∃ steps final, fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
      ((word p s h seed app).drop (20*p)) final ∧
      atomRepresents (word p s h seed app) p m ys final := by
  let u := word p s h seed app
  let t := s+4-(21*seed.length+20*p)
  let xs := seed.map Atom.bit ++ List.replicate (t*s) Atom.neutral
  have hinit := startup_atom_queue p s h seed app hp (by omega) hseed hsize
  have hrep : atomRepresents u p 0 xs ((atomQueue u xs).drop (phase p 0)) := by
    exact ⟨hinit.2.2, rfl⟩
  obtain ⟨k, final, hr, hf⟩ := atom_run_physical p s h seed app n 0 m xs ys _
    hp (by omega) hs hbound hzero hrep hrun
  exact ⟨s+t*s+k, final, fifoRun_append (20*p) (binaryProduction u) hinit.1 hr, hf⟩

/-- If an ordinary schedule reaches the exceptional 1 at h, the physical FIFO
    reaches its phase-cut queue before any exceptional firing. -/
theorem startup_to_firing_frontier (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (n : Nat) (rest : List Atom) (hp : 0 < p) (hs : 21*p ≤ s)
    (hseed : seed ≠ []) (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ m, 21*(app m).length ≤ s) (hzero : app 0 ≠ [])
    (hrun : AtomRun p s h app n 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral)
      h (.bit true :: rest)) :
    ∃ steps, fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
      ((word p s h seed app).drop (20*p))
      ((atomQueue (word p s h seed app) (.bit true :: rest)).drop (phase p h)) := by
  obtain ⟨steps, final, hr, hrep⟩ := startup_then_atom_run p s h seed app n h
    (.bit true :: rest) hp hs hseed hsize hbound hzero hrun
  exact ⟨steps, by simpa [hrep.2] using hr⟩

theorem atomBits_append (xs ys : List Atom) : atomBits (xs ++ ys) = atomBits xs ++ atomBits ys := by
  simp [atomBits, List.flatMap_append]

theorem atomBits_padding (p s m : Nat) :
    atomBits (List.replicate p .epsilon ++ List.replicate
      (if m = 0 then s-21*p+1 else s-21*p) .neutral) = [] := by
  simp [atomBits, List.flatMap_append, List.flatMap_replicate]

theorem atomBits_one_output (s m : Nat) (app : Nat → List Bool) :
    atomBits ((app m).map Atom.bit ++ List.replicate
      (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral) = app m := by
  simp [atomBits, List.flatMap_append, List.flatMap_replicate, List.flatMap_map]

/-- Exact projected effect of a head bit, including an arbitrary interspersed suffix. -/
theorem atom_bit_decoding (p s h m : Nat) (app : Nat → List Bool) (rest : List Atom)
    (hmh : m ≠ h) :
    atomBits (.bit false :: rest) = false :: atomBits rest ∧
    atomBits (rest ++ (List.replicate p .epsilon ++ List.replicate
      (if m = 0 then s-21*p+1 else s-21*p) .neutral)) = atomBits rest ∧
    atomBits (.bit true :: rest) = true :: atomBits rest ∧
    atomBits (rest ++ ((app m).map Atom.bit ++ List.replicate
      (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral)) =
        atomBits rest ++ app m := by
  simp [atomBits, List.flatMap_append, List.flatMap_map, List.flatMap_replicate]

theorem atom_silent_decoding (p s m : Nat) (rest : List Atom) :
    atomBits (.neutral :: rest) = atomBits rest ∧
    atomBits (rest ++ List.replicate s .neutral) = atomBits rest ∧
    atomBits (.epsilon :: rest) = atomBits rest ∧
    atomBits (rest ++ (List.replicate p .epsilon ++ List.replicate
      (if m = 0 then s-21*p+1 else s-21*p) .neutral)) = atomBits rest := by
  simp [atomBits, List.flatMap_append, List.flatMap_replicate]

/-- Bit projection alone does not determine the cyclic phase: an isolated epsilon
    preserves the projected data while advancing the physical appendant index. -/
theorem projection_does_not_determine_phase :
    ∃ xs ys, AtomStep 2 42 1 (fun _ => []) 0 xs 1 ys ∧
      atomBits xs = [false] ∧ atomBits ys = [false] := by
  refine ⟨[.epsilon, .bit false], [.bit false, .epsilon, .epsilon, .neutral], ?_, ?_, ?_⟩
  · exact AtomStep.epsilon 0 [.bit false]
  · decide
  · decide

#print axioms projection_does_not_determine_phase

#print axioms atom_bit_decoding
#print axioms atom_silent_decoding

#print axioms startup_to_firing_frontier

#print axioms startup_atom_queue
#print axioms startup_then_atom_run

#print axioms atom_run_physical
#print axioms atom_step_nonempty

#print axioms atom_step_physical

#print axioms atom_emit_padding
#print axioms atom_emit_one

#print axioms startup_represents

#print axioms startup_seed_exact

#print axioms startup_completion
#print axioms neutral_traversal
#print axioms neutral_samples
#print axioms emit_paddingRow
#print axioms emit_oneRow
#print axioms startup_exact
#print axioms input_emission
#print axioms startup_first_stage
#print axioms indices
#print axioms track_one
#print axioms track_length
#print axioms interleave_index
end NearyPCP4.Table1
