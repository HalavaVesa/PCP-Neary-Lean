import NearyPCP4.TileSoundness

/-! Structural segmentation of arbitrary complete matches. -/
namespace NearyPCP4.TileDecoding
open NearyPCP4 NearyPCP4.TileSoundness

/-- Each list has a maximal initial deletion run, possibly empty, followed
by either the end or a control. -/
theorem split_deletions (xs : List (Fin 4)) :
    ∃ ds rest, xs = ds ++ rest ∧ (∀ i ∈ ds, deletion i) ∧
      (rest = [] ∨ ∃ j suf, rest = j :: suf ∧ (j.val = 0 ∨ j.val = 1)) := by
  induction xs with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons i xs ih =>
    by_cases hi : deletion i
    · obtain ⟨ds, rest, eq, hd, hr⟩ := ih
      refine ⟨i :: ds, rest, by simp [eq], ?_, hr⟩
      intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact hi
      · exact hd j hj
    · refine ⟨[], i :: xs, rfl, by simp, Or.inr ⟨i, xs, rfl, ?_⟩⟩
      have hb := i.isLt
      simp only [deletion, not_or] at hi
      omega

/-- A control with its successive maximal deletion runs. The count depends
on the *next* control, since D supplies one bottom zero before its marker. -/
inductive Segments (β : Nat) : List (Fin 4) → Prop
  | last (i : Fin 4) (ds : List (Fin 4))
      (hi : i.val = 0 ∨ i.val = 1) (hd : ∀ t ∈ ds, deletion t)
      (hcount : ds.length + 1 = β) : Segments β (i :: ds)
  | next (i j : Fin 4) (ds suf : List (Fin 4))
      (hi : i.val = 0 ∨ i.val = 1) (hd : ∀ t ∈ ds, deletion t)
      (hcount : (j.val = 0 ∧ ds.length + 1 = β) ∨
        (j.val = 1 ∧ ds.length + 2 = β))
      (tail : Segments β (j :: suf)) : Segments β (i :: ds ++ j :: suf)

theorem segment_from_control (β : Nat) (m : List Sym) (xs : List (Fin 4))
    (hsol : solution β m xs) :
    ∀ tail pre i, xs = pre ++ i :: tail → (i.val = 0 ∨ i.val = 1) →
      Segments β (i :: tail) := by
  intro tail
  induction hn : tail.length using Nat.strongRecOn generalizing tail with
  | ind n ih =>
    intro pre i heq hi
    obtain ⟨ds, rest, hsplit, hd, hend⟩ := split_deletions tail
    rcases hend with hend | ⟨j, suf, hend, hj⟩
    · subst rest
      simp only [List.append_nil] at hsplit
      subst tail
      apply Segments.last i ds hi hd
      apply final_control_spacing β m xs pre ds i hsol _ hi hd
      simpa using heq
    · subst rest
      have hxs : xs = pre ++ [i] ++ ds ++ [j] ++ suf := by
        simpa [hsplit, List.append_assoc] using heq
      have hc := control_spacing β m xs pre ds suf i j hsol hxs hi hj hd
      have hlt : suf.length < tail.length := by rw [hsplit]; simp; omega
      have ht := ih suf.length (by omega) suf rfl (pre ++ [i] ++ ds) j
        (by simpa [List.append_assoc] using hxs) hj
      rw [hsplit]
      exact Segments.next i j ds suf hi hd hc ht

/-- No schedule assumption: every ordinary solution has a full segmentation. -/
theorem solution_segments (β : Nat) (m : List Sym) (xs : List (Fin 4))
    (hsol : solution β m xs) : Segments β xs := by
  obtain ⟨rest, rfl⟩ := solution_starts_A β m xs hsol
  exact segment_from_control β m _ hsol rest [] 0 rfl (Or.inl rfl)

/-- Top word after moving D's first b into the preceding segment. -/
def shiftedTop (xs : List (Fin 4)) : List Sym :=
  (topSymbols xs).drop (if xs.head?.map Fin.val = some 1 then 1 else 0)

def readOf (i : Fin 4) : Sym := if i.val = 0 then .c else .b

def borrow (i : Fin 4) : List Sym := if i.val = 1 then [.b] else []

theorem shifted_cons (i : Fin 4) (xs : List (Fin 4))
    (hi : i.val = 0 ∨ i.val = 1) :
    shiftedTop (i :: xs) = readOf i :: topSymbols xs ∧
    controlReads (i :: xs) = readOf i :: controlReads xs := by
  rcases i with ⟨i, bound⟩
  simp only at hi
  rcases hi with hi | hi <;> subst i <;>
    simp [shiftedTop, topSymbols, controlReads, readOf]

theorem deletion_reads (ds : List (Fin 4)) (hd : ∀ i ∈ ds, deletion i) :
    controlReads ds = [] := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    have hi := hd i (by simp)
    have ht : ∀ i ∈ ds, deletion i := by intro i h; exact hd i (by simp [h])
    rcases i with ⟨i, bound⟩
    rcases hi with hi | hi <;> simp only at hi <;> subst i <;>
      change controlReads ds = [] <;> exact ih ht

theorem topSymbols_append (xs ys : List (Fin 4)) :
    topSymbols (xs ++ ys) = topSymbols xs ++ topSymbols ys := by simp [topSymbols]

theorem controlReads_append (xs ys : List (Fin 4)) :
    controlReads (xs ++ ys) = controlReads xs ++ controlReads ys := by simp [controlReads]

theorem top_borrow (i : Fin 4) (xs : List (Fin 4))
    (hi : i.val = 0 ∨ i.val = 1) :
    topSymbols (i :: xs) = borrow i ++ shiftedTop (i :: xs) := by
  rcases i with ⟨i, bound⟩
  simp only at hi
  rcases hi with hi | hi <;> subst i <;>
    simp [borrow, shiftedTop, topSymbols]

/-- The shifted top splits into equally sized read-headed chunks.  For a D
control its first b is borrowed by the preceding chunk; its second is the
head of its own chunk. -/
theorem segments_chunks {β : Nat} {xs : List (Fin 4)} (hs : Segments β xs) :
    ∃ chunks : List (List Sym),
      shiftedTop xs = chunks.flatten ∧
      chunks.map List.head? = (controlReads xs).map some ∧
      ∀ c ∈ chunks, c.length = β := by
  induction hs with
  | last i ds hi hd hc =>
    let c := readOf i :: topSymbols ds
    refine ⟨[c], ?_, ?_, ?_⟩
    · simpa [c] using (shifted_cons i ds hi).1
    · simp [c, (shifted_cons i ds hi).2, deletion_reads ds hd]
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      simp [c, deletion_top_length ds hd, hc]
  | next i j ds suf hi hd hc ht ih =>
    obtain ⟨chunks, hword, hreads, hsize⟩ := ih
    let c := readOf i :: (topSymbols ds ++ borrow j)
    refine ⟨c :: chunks, ?_, ?_, ?_⟩
    · change shiftedTop (i :: (ds ++ j :: suf)) = (c :: chunks).flatten
      rw [(shifted_cons i (ds ++ j :: suf) hi).1, topSymbols_append,
        top_borrow j suf (by rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]), hword]
      simp [c, List.append_assoc]
    · change (c :: chunks).map List.head? = (controlReads (i :: (ds ++ j :: suf))).map some
      rw [(shifted_cons i (ds ++ j :: suf) hi).2, controlReads_append,
        deletion_reads ds hd]
      simp [c, hreads]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rcases hc with ⟨hj, hn⟩ | ⟨hj, hn⟩
        · simp [c, borrow, hj, deletion_top_length ds hd, hn]
        · have hne : j.val ≠ 0 := by omega
          simp [c, borrow, hj, deletion_top_length ds hd]
          omega
      · exact hsize x hx

theorem chunks_length (β : Nat) (chunks : List (List Sym))
    (hs : ∀ c ∈ chunks, c.length = β) :
    chunks.flatten.length = chunks.length * β := by
  induction chunks with
  | nil => simp
  | cons c cs ih =>
    have hc := hs c (by simp)
    have ht : ∀ x ∈ cs, x.length = β := by intro x hx; exact hs x (by simp [hx])
    simp only [List.flatten_cons, List.length_append, hc, ih ht, List.length_cons,
      Nat.succ_mul]
    omega

theorem chunks_sample (β : Nat) (hβ : 0 < β) (chunks : List (List Sym))
    (hs : ∀ c ∈ chunks, c.length = β) : ∀ j, j < chunks.length →
      chunks.flatten[j * β]? = ((chunks.map List.head?)[j]?).bind id := by
  induction chunks with
  | nil => simp
  | cons c cs ih =>
    intro j hj
    have hc := hs c (by simp)
    have ht : ∀ x ∈ cs, x.length = β := by intro x hx; exact hs x (by simp [hx])
    cases j with
    | zero =>
      have hne : c ≠ [] := by intro h; simp [h] at hc; omega
      cases c with
      | nil => contradiction
      | cons a rest => simp
    | succ j =>
      have he : (j+1)*β - c.length = j*β := by rw [hc, Nat.add_mul]; simp
      simp only [List.flatten_cons, List.map_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [hc, Nat.add_mul]; omega), he]
      exact ih ht j (by simp at hj; omega)

/-- Both the exact global length and all β-spaced reads are consequences of
ordinary matching; no prefix or witness-minimality condition is assumed. -/
theorem solution_length_alignment (β : Nat) (m : List Sym) (xs : List (Fin 4))
    (hβ : 0 < β) (hsol : solution β m xs) :
    (topSymbols xs).length = β + ((controlReads xs).drop 1).length * β ∧
    (∀ j, j < ((controlReads xs).drop 1).length →
      (topSymbols xs)[β + j * β]? = ((controlReads xs).drop 1)[j]?) := by
  have hs := solution_segments β m xs hsol
  obtain ⟨rest, he⟩ := solution_starts_A β m xs hsol
  have hshift : shiftedTop xs = topSymbols xs := by rw [he]; rfl
  have hread : controlReads xs = Sym.c :: controlReads rest := by
    rw [he]; exact (shifted_cons 0 rest (Or.inl rfl)).2
  obtain ⟨chunks, hw, hr, hz⟩ := segments_chunks hs
  rw [hshift] at hw
  have hcl : chunks.length = (controlReads xs).length := by
    have h := congrArg List.length hr
    simpa using h
  constructor
  · rw [hw, chunks_length β chunks hz, hcl, hread]
    simp [Nat.add_mul, Nat.add_comm]
  · intro j hj
    rw [hread] at hj
    have hj' : j+1 < chunks.length := by rw [hcl, hread]; simp at *; omega
    have h := chunks_sample β hβ chunks hz (j+1) hj'
    rw [← hw] at h
    have hget := congrArg (fun l : List (Option Sym) => l[j+1]?) hr
    rw [hread] at hget
    simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_map] at hget
    have : ((chunks.map List.head?)[j+1]?).bind id = (controlReads rest)[j]? := by
      rw [List.getElem?_map]
      rw [hget]
      cases (controlReads rest)[j]? <;> rfl
    rw [this] at h
    simpa [hread, Nat.add_mul, Nat.add_comm] using h

/-- Prefix before the incomplete 10 marker of a control. -/
def front (β : Nat) (m : List Sym) (i : Fin 4) : Word :=
  if i.val = 0 then [true] ++ encode β m else [false]

theorem control_bot_form (β : Nat) (m : List Sym) (i : Fin 4) (tail : List (Fin 4))
    (hi : i.val = 0 ∨ i.val = 1) :
    bot β m (i :: tail) = front β m i ++ [true, false] ++ bot β m tail := by
  rcases i with ⟨i, bound⟩
  simp only at hi
  rcases hi with hi | hi <;> subst i <;>
    simp [front, bot, tiles, List.append_assoc]

/-- Decode the pending 10 marker in a control segment.  The single leading
zero of D completes the previous b, and its own marker starts the next b. -/
theorem segments_bottom {β : Nat} (m : List Sym) {xs : List (Fin 4)}
    (hs : Segments β xs) :
    ∀ i tail, xs = i :: tail →
      bot β m xs = front β m i ++ encode β
        (Sym.b :: productions (binaryProduction (Sym.c :: m ++ [Sym.b])) (controlReads tail)) := by
  induction hs with
  | last i ds hi hd hc =>
    intro j tail he
    have hj : j = i := by cases he; rfl
    have ht : tail = ds := by cases he; rfl
    subst j; subst tail
    rw [control_bot_form β m i ds hi, deletion_bottom β m ds hd, deletion_reads ds hd]
    simp only [productions, List.flatMap_nil, encode, List.flatMap_nil]
    have hrep : false :: List.replicate ds.length false = List.replicate β false := by
      rw [← hc, List.replicate_succ]
    simp [code, ← hrep, List.append_assoc]
  | next i j ds suf hi hd hc ht ih =>
    intro k tail he
    have hk : k = i := by cases he; rfl
    have htail : tail = ds ++ j :: suf := by cases he; rfl
    subst k; subst tail
    have hj : j.val = 0 ∨ j.val = 1 := by rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have hind := ih j suf rfl
    change bot β m (i :: (ds ++ j :: suf)) = _
    rw [control_bot_form β m i (ds ++ j :: suf) hi, bot_append,
      deletion_bottom β m ds hd, hind, controlReads_append, deletion_reads ds hd]
    simp only [List.nil_append]
    rw [(shifted_cons j suf hj).2]
    rw [show productions (binaryProduction (Sym.c :: m ++ [Sym.b]))
      (readOf j :: controlReads suf) = binaryProduction (Sym.c :: m ++ [Sym.b]) (readOf j) ++
      productions (binaryProduction (Sym.c :: m ++ [Sym.b])) (controlReads suf) by rfl]
    simp only [encode_cons, encode_append]
    rcases j with ⟨j, bound⟩
    simp only at hj hc
    rcases hc with ⟨hj, hn⟩ | ⟨hj, hn⟩ <;> subst j
    · have hrep : false :: List.replicate ds.length false = List.replicate β false := by
        rw [← hn, List.replicate_succ]
      simp only [front, readOf, binaryProduction, code]
      rw [← hrep]
      simp [code, encode, List.append_assoc]
      simpa [encode, List.append_assoc] using congrArg (fun z => z ++ encode β (productions (binaryProduction (Sym.c :: m ++ [Sym.b])) (controlReads suf))) hrep
    · have hrep : false :: List.replicate ds.length false ++ [false] = List.replicate β false := by
        rw [← hn, List.replicate_succ, List.replicate_succ]
        simp only [List.cons_append, List.cons.injEq, true_and]
        induction ds.length with
        | zero => rfl
        | succ n ih => simpa [List.replicate_succ] using congrArg (List.cons false) ih
      simp only [front, readOf, binaryProduction, code]
      rw [← hrep]
      simp [code, encode, List.append_assoc]
      simpa [encode, List.append_assoc] using congrArg (fun z => z ++ encode β (productions (binaryProduction (Sym.c :: m ++ [Sym.b])) (controlReads suf))) hrep

/-- The actual bottom row decodes to the initial word followed by the
productions of all controls except the initial A. -/
theorem solution_bottom (β : Nat) (m : List Sym) (xs : List (Fin 4))
    (hsol : solution β m xs) :
    bot β m xs = encode β
      ((Sym.c :: m ++ [Sym.b]) ++ productions (binaryProduction (Sym.c :: m ++ [Sym.b]))
        ((controlReads xs).drop 1)) := by
  obtain ⟨rest, he⟩ := solution_starts_A β m xs hsol
  have hs := solution_segments β m xs hsol
  have hb := segments_bottom m hs 0 rest he
  rw [he, (shifted_cons 0 rest (Or.inl rfl)).2]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [he] at hb
  simp only [front] at hb
  rw [hb]
  simp [encode_cons, encode_append, code, List.append_assoc]

/-- Unrestricted ordinary matching implies halting of the raw binary tag
system, including β=2. Only the usual positive size bound is imposed. -/
theorem ordinary_match_halts (β : Nat) (m : List Sym) (xs : List (Fin 4))
    (hβ : 0 < β) (hU : β ≤ (Sym.c :: m ++ [Sym.b]).length)
    (hsol : solution β m xs) : halts β m := by
  obtain ⟨hlen, halign⟩ := solution_length_alignment β m xs hβ hsol
  exact matched_plan_halts β m xs hβ hU hsol (solution_bottom β m xs hsol) hlen halign

/-- Conversely, each defined tag transition is a FIFO transition. -/
theorem reaches_fifoRun (β : Nat) (m : List Sym) (n : Nat) (w v : List Sym)
    (h : reaches β m n w = some v) :
    fifoRun β (binaryProduction (Sym.c :: m ++ [Sym.b])) n w v := by
  induction n generalizing w with
  | zero =>
    simp only [reaches, Option.some.injEq] at h
    subst v
    exact fifoRun.zero _
  | succ n ih =>
    simp only [reaches] at h
    cases he : tagStep β m w with
    | none => simp [he] at h
    | some u =>
      have st := (fifoStep_tagStep β m w u).mpr he
      have hr := ih u (by simpa [he] using h)
      exact fifoRun.cons st hr

#print axioms reaches_fifoRun
#print axioms segments_bottom
#print axioms solution_bottom
#print axioms ordinary_match_halts
#print axioms segments_chunks
#print axioms chunks_sample
#print axioms solution_length_alignment
#print axioms split_deletions
#print axioms segment_from_control
#print axioms solution_segments
end NearyPCP4.TileDecoding
