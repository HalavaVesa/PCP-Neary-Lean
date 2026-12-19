import Lean

/-! Literal equation (10), Neary, pp. 14–15; partial audit, not an undecidability proof. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4

abbrev Word := List Bool
inductive Sym where | b | c deriving DecidableEq, Repr

def code (β : Nat) : Sym → Word
  | .c => [true]
  | .b => true :: List.replicate β false

def encode (β : Nat) (w : List Sym) : Word := w.flatMap (code β)

def tiles (β : Nat) (middle : List Sym) : Fin 4 → Word × Word
  | ⟨0, _⟩ => ([true], [true] ++ encode β middle ++ [true, false])
  | ⟨1, _⟩ => (code β .b ++ code β .b, [false, true, false])
  | ⟨2, _⟩ => ([true], [false])
  | ⟨3, _⟩ => (code β .b, [false])

def top (β : Nat) (m : List Sym) (xs : List (Fin 4)) : Word :=
  xs.flatMap (fun i => (tiles β m i).1)
def bot (β : Nat) (m : List Sym) (xs : List (Fin 4)) : Word :=
  xs.flatMap (fun i => (tiles β m i).2)
def solution (β : Nat) (m : List Sym) (xs : List (Fin 4)) : Prop :=
  xs ≠ [] ∧ top β m xs = bot β m xs

-- Definition 4 on p. 3, with the production c ↦ c middle b.
def tagStep (β : Nat) (middle : List Sym) (w : List Sym) : Option (List Sym) :=
  if w.length < β then none else
    match w with
    | [] => none
    | x :: _ => some (w.drop β ++ match x with | .b => [.b] | .c => .c :: middle ++ [.b])

-- The hypotheses below are the explicit arithmetic/shape consequences used
-- in Section 4, NOT the complete Table 1 source construction.
def sourceShape (β s : Nat) (middle : List Sym) : Prop :=
  (∃ p, p > 0 ∧ β = 20 * p) ∧
  (∃ z, s = z * (β - 1) + 1) ∧
  middle.length = s * β - 2 ∧
  ∀ i, i < middle.length → i % 2 = 0 → middle[i]? = some .b

def initial (β : Nat) (middle : List Sym) : List Sym :=
  (Sym.c :: middle ++ [Sym.b]).drop β

def reaches (β : Nat) (middle : List Sym) : Nat → List Sym → Option (List Sym)
  | 0, w => some w
  | n + 1, w => (tagStep β middle w).bind (reaches β middle n)

def halts (β : Nat) (middle : List Sym) : Prop :=
  ∃ n w, reaches β middle n (initial β middle) = some w ∧ w.length < β

def terminal (β : Nat) : Word :=
  (List.replicate (β - 1) (code β .b)).flatten ++ [true] ++ List.replicate (β - 1) false

-- Right-ahead residual semantics: compare top with residual followed by bottom.
def advance (t : Word × Word) (v : Word) : Option Word :=
  if t.1.isPrefixOf (v ++ t.2) then some ((v ++ t.2).drop t.1.length) else none

def run (β : Nat) (middle : List Sym) : Word → List (Fin 4) → Option Word
  | v, [] => some v
  | v, i :: is => (advance (tiles β middle i) v).bind (fun v' => run β middle v' is)

-- A terminal b-run at the actual deletion number 20. A short-deletion
-- step is legal, although it is not the paper's prescribed first tile.
theorem unintended_terminal_step_20 (middle : List Sym) :
    run 20 middle (terminal 20) [3] =
      some ((List.replicate 18 (code 20 .b)).flatten ++ [true] ++
        List.replicate 20 false) := by
  rfl

-- All-zero right residuals cannot accept any of the four top words.
theorem dead_zero_residual_20 (middle : List Sym) :
    ∀ i : Fin 4, advance (tiles 20 middle i) (List.replicate 19 false) = none := by
  intro ⟨i, hi⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with h | h | h | h <;> subst i <;> rfl

-- An illegal deviation can finish at a dead zero residual (a small
-- illustrative parameter, not a Table 1 source instance).
theorem wrong_terminal_dead_2 (middle : List Sym) :
    run 2 middle (terminal 2) [3, 3] = some [false] := by
  rfl

-- Smaller instance: the paper's advertised drain, checked as a closed trace.
theorem terminal_drain_2 (middle : List Sym) :
    run 2 middle (terminal 2) [1, 3] = some [] := by
  rfl

-- A nonempty zero-led right residual is permanently dead: even A has a
-- top beginning with true. No assumption on beta or the middle is needed.
theorem dead_zero_head (β : Nat) (middle : List Sym) (v : Word) :
    ∀ i : Fin 4, advance (tiles β middle i) (false :: v) = none := by
  intro ⟨i, hi⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with h | h | h | h <;> subst i <;> rfl

-- Every nonempty ordinary match begins with A, independent of whether
-- later prefixes are right-ahead or top-ahead.
theorem solution_starts_A (β : Nat) (middle : List Sym) (xs : List (Fin 4))
    (h : solution β middle xs) : ∃ rest, xs = (0 : Fin 4) :: rest := by
  rcases h with ⟨hn, heq⟩
  cases xs with
  | nil => exact False.elim (hn rfl)
  | cons i rest =>
    have hi : i.val = 0 := by
      rcases i with ⟨n, hn⟩
      have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases cases with h | h | h | h
      · exact h
      · subst n; simp [top, bot, tiles, code] at heq
      · subst n; simp [top, bot, tiles, code] at heq
      · subst n; simp [top, bot, tiles, code] at heq
    have h0 : i = (0 : Fin 4) := Fin.ext hi
    exact ⟨rest, by simp [h0]⟩

-- Every successful tag step appends a nonempty production. This is independent
-- of the Table 1 hypotheses and applies even at exactly the deletion length.
theorem tagStep_nonempty (β : Nat) (middle w w' : List Sym)
    (h : tagStep β middle w = some w') : w' ≠ [] := by
  unfold tagStep at h
  split at h
  · simp at h
  · cases w with
    | nil => simp at h
    | cons x xs =>
      cases x <;> simp only [Option.some.injEq] at h <;> subst w' <;> simp

-- A successful step cannot originate from a short source configuration.
theorem tagStep_long (β : Nat) (middle w w' : List Sym)
    (h : tagStep β middle w = some w') : β ≤ w.length := by
  unfold tagStep at h
  split at h
  · simp at h
  · omega

-- The emitted production determines the new length exactly.
theorem tagStep_length (β : Nat) (middle w w' : List Sym)
    (h : tagStep β middle w = some w') :
    w'.length = w.length - β +
      (match w.head? with | some .b => 1 | some .c => middle.length + 2 | none => 0) := by
  unfold tagStep at h
  split at h
  · simp at h
  · cases w with
    | nil => simp at h
    | cons x xs =>
      cases x <;> simp only [Option.some.injEq] at h <;> subst w' <;> simp [Nat.add_comm, Nat.add_left_comm]

-- All successful steps end in b, regardless of the input suffix.
theorem tagStep_ends_b (β : Nat) (middle w w' : List Sym)
    (h : tagStep β middle w = some w') : ∃ pre, w' = pre ++ [.b] := by
  unfold tagStep at h
  split at h
  · simp at h
  · cases w with
    | nil => simp at h
    | cons x xs =>
      cases x <;> simp only [Option.some.injEq] at h <;> subst w'
      · exact ⟨_, rfl⟩
      · exact ⟨(Sym.c :: xs).drop β ++ (Sym.c :: middle), by simp [List.append_assoc]⟩

-- The printed halt row is too long if read literally as bb c^(s-1).
-- For the legal table regime s ≥ 1, it has s+1 entries, not s.
theorem literal_halt_track_length (s : Nat) (hs : 1 ≤ s) :
    ([Sym.b, Sym.b] ++ List.replicate (s - 1) Sym.c).length = s + 1 := by
  simp
  omega

-- The proposed, not original, exceptional track has exactly s symbols.
theorem repaired_halt_track_length (s : Nat) (hs : 2 ≤ s) :
    ([Sym.b, Sym.b] ++ List.replicate (s - 2) Sym.c).length = s := by
  simp
  omega

-- The p. 13 production must change along with the table row.
def emit (u : List Sym) (track : List Sym) : List Sym :=
  track.flatMap (fun x => match x with | .b => [.b] | .c => u)

theorem repaired_halt_emission (u : List Sym) (s : Nat) :
    emit u ([Sym.b, Sym.b] ++ List.replicate (s - 2) Sym.c) =
      [Sym.b, Sym.b] ++ (List.replicate (s - 2) u).flatten := by
  simp only [emit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
  congr 1
  induction (s - 2) with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.flatMap_cons, ih]

-- A single effective choice meets any finite combined lower bound as well
-- as the congruence used in Section 4.
theorem effective_size (β bound : Nat) (hβ : 2 ≤ β) :
    let s := (bound + 1) * (β - 1) + 1
    bound < s ∧ ∃ z, s = z * (β - 1) + 1 := by
  dsimp
  constructor
  · have h : 1 ≤ β - 1 := by omega
    have hm : bound + 1 ≤ (bound + 1) * (β - 1) := by
      simpa using Nat.mul_le_mul_left (bound + 1) h
    omega
  · exact ⟨bound + 1, rfl⟩

-- A positive short length divisible by β-1 is exactly the drain length.
theorem positive_short_multiple (β len : Nat) (hβ : 2 ≤ β)
    (hpos : 0 < len) (hshort : len < β) (hdiv : (β - 1) ∣ len) :
    len = β - 1 := by
  obtain ⟨k, hk⟩ := hdiv
  have hkpos : 0 < k := by
    cases k with
    | zero => simp at hk; omega
    | succ k => omega
  have hlow : β - 1 ≤ (β - 1) * k := by
    simpa using Nat.mul_le_mul_left (β - 1) hkpos
  omega

/-! Physical FIFO engine, adapted from PCP5 Simulation.lean:183--228,
665--678 and 1008--1060. No compiled PCP5 tracks are used. -/
section FIFO
variable {α : Type}

def fifoStep (β : Nat) (prod : α → List α) (w v : List α) : Prop :=
  ∃ a rest, w = a :: rest ∧ β ≤ w.length ∧ v = w.drop β ++ prod a

inductive fifoRun (β : Nat) (prod : α → List α) : Nat → List α → List α → Prop
  | zero (w) : fifoRun β prod 0 w w
  | cons {n u v w} : fifoStep β prod u v → fifoRun β prod n v w →
      fifoRun β prod (n+1) u w

def chunk (c : α × List α) : List α := c.1 :: c.2
def chunkWord (cs : List (α × List α)) : List α := cs.flatMap chunk
def chunkOutput (prod : α → List α) (cs : List (α × List α)) : List α :=
  cs.flatMap (fun c => prod c.1)

theorem fifo_chunks (β : Nat) (prod : α → List α)
    (cs : List (α × List α)) (tail : List α)
    (size : ∀ c ∈ cs, (chunk c).length = β) :
    fifoRun β prod cs.length (chunkWord cs ++ tail) (tail ++ chunkOutput prod cs) := by
  induction cs generalizing tail with
  | nil => simp [chunkWord, chunkOutput, fifoRun.zero]
  | cons c cs ih =>
    have hc : (chunk c).length = β := size c (by simp)
    have hs : ∀ d ∈ cs, (chunk d).length = β := by
      intro d hd; exact size d (by simp [hd])
    have hstep : fifoStep β prod (chunkWord (c :: cs) ++ tail)
        (chunkWord cs ++ (tail ++ prod c.1)) := by
      refine ⟨c.1, c.2 ++ chunkWord cs ++ tail, ?_, ?_, ?_⟩
      · simp [chunkWord, chunk, List.append_assoc]
      · simp only [chunkWord, List.flatMap_cons, List.length_append]
        omega
      · simp [chunkWord, hc, List.append_assoc]
    have ht := ih (tail ++ prod c.1) hs
    have ht' : fifoRun β prod cs.length (chunkWord cs ++ (tail ++ prod c.1))
        (tail ++ chunkOutput prod (c :: cs)) := by
      simpa [chunkOutput, List.append_assoc] using ht
    exact fifoRun.cons hstep ht'

theorem fifo_crossing (β : Nat) (prod : α → List α) (a : α)
    (rest waiting : List α) (hshort : (a :: rest).length ≤ β)
    (hlen : β ≤ (a :: rest ++ waiting).length) :
    fifoStep β prod (a :: rest ++ waiting)
      (waiting.drop (β - (a :: rest).length) ++ prod a) := by
  refine ⟨a, rest ++ waiting, rfl, hlen, ?_⟩
  change waiting.drop (β - (a :: rest).length) ++ prod a =
    ((a :: rest) ++ waiting).drop β ++ prod a
  rw [List.drop_append, List.drop_eq_nil_of_le hshort]
  simp

theorem fifo_output_lower (prod : α → List α) (cs : List (α × List α))
    (hnonempty : ∀ a, 1 ≤ (prod a).length) :
    cs.length ≤ (chunkOutput prod cs).length := by
  induction cs with
  | nil => simp [chunkOutput]
  | cons x xs ih =>
    simp only [chunkOutput, List.flatMap_cons, List.length_append, List.length_cons] at *
    have h := hnonempty x.1
    omega

theorem fifoRun_append (β : Nat) (prod : α → List α) {n k : Nat} {u v w : List α}
    (r : fifoRun β prod n u v) (t : fifoRun β prod k v w) :
    fifoRun β prod (n+k) u w := by
  induction r with
  | zero => simpa using t
  | @cons n u v x st r ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using fifoRun.cons st (ih t)

theorem fifo_self_funded (β : Nat) (prod : α → List α)
    (cs : List (α × List α)) (a : α) (rest waiting : List α)
    (hsize : ∀ x ∈ cs, (chunk x).length = β)
    (hshort : (a :: rest).length ≤ β) (hcount : β - 1 ≤ cs.length)
    (hnonempty : ∀ x, 1 ≤ (prod x).length) :
    fifoRun β prod (cs.length + 1) (chunkWord cs ++ ((a :: rest) ++ waiting))
      ((waiting ++ chunkOutput prod cs).drop (β - (a :: rest).length) ++ prod a) := by
  have hlen := fifo_output_lower prod cs hnonempty
  have hlegal : β ≤ ((a :: rest) ++ (waiting ++ chunkOutput prod cs)).length := by
    simp only [List.length_append, List.length_cons] at *
    omega
  have hrun := fifo_chunks β prod cs ((a :: rest) ++ waiting) hsize
  have hstep := fifo_crossing β prod a rest (waiting ++ chunkOutput prod cs) hshort hlegal
  have hlast : fifoRun β prod 1 ((a :: rest) ++ (waiting ++ chunkOutput prod cs))
      ((waiting ++ chunkOutput prod cs).drop (β - (a :: rest).length) ++ prod a) :=
    fifoRun.cons hstep (fifoRun.zero _)
  apply fifoRun_append β prod hrun
  simpa [List.append_assoc] using hlast

end FIFO

section PhysicalSampling
variable {α : Type}

theorem physical_chunks {α : Type} (β n : Nat) (xs : List α)
    (hβ : 0 < β) (hlo : n * β < xs.length)
    (hhi : xs.length ≤ (n + 1) * β) :
    ∃ (cs : List (α × List α)) (a : α) (rest : List α),
      cs.length = n ∧ chunkWord cs ++ (a :: rest) = xs ∧
      (∀ x ∈ cs, (chunk x).length = β) ∧ (a :: rest).length ≤ β ∧
      (∀ k, k < n → (cs[k]?).map Prod.fst = xs[k * β]?) ∧
      some a = xs[n * β]? := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hlo
    | cons a rest =>
      refine ⟨[], a, rest, by simp, by simp [chunkWord], by simp, ?_, ?_, ?_⟩
      · simpa using hhi
      · intro k hk; omega
      · simp
  | succ n ih =>
    have hfirst : β ≤ xs.length := by
      rw [Nat.succ_mul] at hlo
      omega
    have htail : n * β < (xs.drop β).length := by
      simp only [List.length_drop, Nat.succ_mul] at *; omega
    have htailhi : (xs.drop β).length ≤ (n + 1) * β := by
      simp only [List.length_drop]
      rw [Nat.succ_mul] at hhi
      omega
    obtain ⟨cs, a, rest, hlen, hword, hsize, hshort, hheads, hlast⟩ :=
      ih (xs.drop β) htail htailhi
    have htlen : (xs.take β).length = β := by simp [Nat.min_eq_left hfirst]
    have htne : xs.take β ≠ [] := by
      intro he; rw [he] at htlen; simp at htlen; omega
    obtain ⟨x, tail, heq⟩ := List.exists_cons_of_ne_nil htne
    refine ⟨(x, tail) :: cs, a, rest, by simp [hlen], ?_, ?_, hshort, ?_, ?_⟩
    · simp only [chunkWord, List.flatMap_cons, chunk, List.append_assoc]
      change (x :: tail) ++ (chunkWord cs ++ (a :: rest)) = xs
      rw [hword, ← heq, List.take_append_drop]
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · simpa [chunk, ← heq] using htlen
      · exact hsize y hy
    · intro k hk
      cases k with
      | zero =>
        have hx : some x = xs[0]? := by
          have hh := congrArg (fun l : List α => l[0]?) heq
          simpa [List.getElem?_take, hβ] using hh.symm
        simpa using hx
      | succ k =>
        have hk' : k < n := by omega
        have hh := hheads k hk'
        simpa [List.getElem?_drop, Nat.succ_mul, Nat.add_comm] using hh
    · simpa [List.getElem?_drop, Nat.succ_mul, Nat.add_comm] using hlast

end PhysicalSampling

/-- A sampled physical word is traversed with exact FIFO spill, without
    assuming that appended output is available before it is produced. -/
theorem sampled_self_funded {α : Type} (β n spill : Nat) (prod : α → List α)
    (xs row : List α) (hβ : 0 < β)
    (hlo : n * β < xs.length) (hhi : xs.length ≤ (n+1)*β)
    (halign : (n+1)*β = xs.length + spill)
    (hcount : β-1 ≤ n) (hnonempty : ∀ a, 1 ≤ (prod a).length)
    (hrow : row.length = n+1)
    (hsample : ∀ k, k < n+1 → xs[k*β]? = row[k]?) :
    fifoRun β prod (n+1) xs ((row.flatMap prod).drop spill) := by
  obtain ⟨cs, last, rest, hcs, hword, hsize, hshort, hheads, hlast⟩ :=
    physical_chunks β n xs hβ hlo hhi
  have hchunklen : ∀ cs : List (α × List α),
      (∀ x ∈ cs, (chunk x).length = β) → (chunkWord cs).length = cs.length * β := by
    intro cs hs
    induction cs with
    | nil => simp [chunkWord]
    | cons x xs ih =>
      have hx := hs x (by simp)
      have ht : ∀ y ∈ xs, (chunk y).length = β := by
        intro y hy; exact hs y (by simp [hy])
      change (chunk x ++ chunkWord xs).length = (xs.length+1)*β
      rw [List.length_append, hx, ih ht, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hspill : β - (last :: rest).length = spill := by
    have hw := congrArg List.length hword
    simp only [List.length_append] at hw
    rw [hchunklen cs hsize, hcs] at hw
    rw [Nat.add_mul, Nat.one_mul] at halign
    omega
  have hsample' : cs.map Prod.fst ++ [last] = row := by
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
  have hout : spill ≤ (chunkOutput prod cs).length := by
    have hl := fifo_output_lower prod cs hnonempty
    have hs : spill ≤ β-1 := by
      have : 1 ≤ (last :: rest).length := by simp
      omega
    omega
  have hflat : chunkOutput prod cs ++ prod last = row.flatMap prod := by
    rw [← hsample']
    simp [chunkOutput, List.flatMap_append, List.flatMap_map]
  have heq : (chunkOutput prod cs).drop spill ++ prod last = (row.flatMap prod).drop spill := by
    rw [← hflat, List.drop_append, Nat.sub_eq_zero_of_le hout]
    simp
  have hr := fifo_self_funded β prod cs last rest [] hsize hshort (by omega) hnonempty
  rw [hcs, hspill] at hr
  simpa only [List.nil_append, List.append_nil, hword, heq] using hr


def binaryProduction (u : List Sym) : Sym → List Sym
  | .b => [.b]
  | .c => u

/-- The initial suffix `U[β:]` is traversed in precisely `s-1` steps,
    provided its physical samples really are the specified input-row tail. -/
theorem initial_suffix_samples (β s : Nat) (u row : List Sym)
    (hβ : 0 < β) (hs : β+1 ≤ s) (hu : u.length = s*β)
    (hprod : 1 ≤ u.length) (hrow : row.length = s-1)
    (hsample : ∀ k, k < s-1 → (u.drop β)[k*β]? = row[k]?) :
    fifoRun β (binaryProduction u) (s-1) (u.drop β) (emit u row) := by
  have hs1 : 1 ≤ s := by omega
  have hs2 : 2 ≤ s := by omega
  have hlen : (u.drop β).length = (s-1)*β := by
    simp only [List.length_drop, hu]
    have he : s*β = (s-1)*β+β := by
      have h := congrArg (fun t => t * β) (Nat.sub_add_cancel hs1)
      simpa [Nat.add_mul] using h.symm
    omega
  have hcount : (s-2)+1 = s-1 := by omega
  have hlo : (s-2)*β < (u.drop β).length := by
    rw [hlen, ← hcount, Nat.add_mul, Nat.one_mul]
    omega
  have hhi : (u.drop β).length ≤ ((s-2)+1)*β := by
    rw [hlen, hcount]
    exact Nat.le_refl _
  have ha : ((s-2)+1)*β = (u.drop β).length + 0 := by simp [hlen, hcount]
  have hn : ∀ a, 1 ≤ (binaryProduction u a).length := by
    intro a; cases a <;> simp [binaryProduction, hprod]
  have hr := sampled_self_funded β (s-2) 0 (binaryProduction u) (u.drop β) row
    hβ hlo hhi ha (by omega) hn (by simpa [hcount] using hrow)
    (by simpa [hcount] using hsample)
  have hemit : row.flatMap (binaryProduction u) = emit u row := by
    apply congrArg (fun f => row.flatMap f)
    funext a
    cases a <;> rfl
  rw [hcount, List.drop_zero, hemit] at hr
  exact hr

/-- The next startup b consumes the β−4 b prefix and four symbols of U,
    appending the last b of the truncated final bit object. -/
theorem initial_completion_b (β : Nat) (u tail : List Sym)
    (hβ : 5 ≤ β) (hu : 4 ≤ u.length) :
    fifoStep β (binaryProduction u)
      (List.replicate (β-4) .b ++ u ++ tail)
      (u.drop 4 ++ tail ++ [.b]) := by
  have hb : β-4 = (β-5)+1 := by omega
  rw [hb, List.replicate_succ]
  have short : (Sym.b :: List.replicate (β-5) .b).length ≤ β := by simp; omega
  have legal : β ≤ ((Sym.b :: List.replicate (β-5) .b) ++ (u ++ tail)).length := by
    simp; omega
  have hr := fifo_crossing β (binaryProduction u) Sym.b (List.replicate (β-5) .b)
    (u ++ tail) short legal
  have hspill : β - (Sym.b :: List.replicate (β-5) .b).length = 4 := by simp; omega
  rw [hspill] at hr
  simpa [List.drop_append, Nat.sub_eq_zero_of_le hu, binaryProduction, List.append_assoc] using hr


theorem fifoStep_tagStep (β : Nat) (middle w v : List Sym) :
    fifoStep β (binaryProduction (Sym.c :: middle ++ [Sym.b])) w v ↔
      tagStep β middle w = some v := by
  constructor
  · rintro ⟨a, rest, rfl, hlen, rfl⟩
    cases a <;> simp [tagStep, binaryProduction] <;> omega
  · intro h
    unfold tagStep at h
    split at h
    · simp at h
    · rename_i hlen
      cases w with
      | nil => simp at h
      | cons a rest =>
        refine ⟨a, rest, rfl, by omega, ?_⟩
        cases a <;> simpa [binaryProduction] using h.symm

-- Literal Table 1 object forms, not the PCP5 blocks.
def nearyBlock (u : List Sym) (a : Nat) : List Sym :=
  List.replicate a .b ++ u ++ List.replicate (20 - a) .b

inductive Pending where | neutral | padding | bit (value : Bool)
  deriving DecidableEq, Repr

def unitWord (u : List Sym) (p : Nat) : Pending → List Sym
  | .neutral => u
  | .padding => (List.replicate p (nearyBlock u 8)).flatten
  | .bit v => nearyBlock u (if v then 16 else 12)

def pendingWord (u : List Sym) (p : Nat) (us : List Pending) : List Sym :=
  us.flatMap (unitWord u p)

def pendingBits (us : List Pending) : List Bool :=
  us.flatMap (fun x => match x with | .bit v => [v] | _ => [])

def phase (p m : Nat) : Nat := (20*p - 20*m + 4) % (20*p)

def represents (u : List Sym) (p m : Nat) (bits : List Bool) (w : List Sym) : Prop :=
  ∃ first rest, pendingBits (first :: rest) = bits ∧
    phase p m < (unitWord u p first).length ∧
    w = (pendingWord u p (first :: rest)).drop (phase p m)

@[simp] theorem pendingWord_append (u : List Sym) (p : Nat) (xs ys : List Pending) :
    pendingWord u p (xs ++ ys) = pendingWord u p xs ++ pendingWord u p ys := by
  simp [pendingWord]

@[simp] theorem pendingBits_append (xs ys : List Pending) :
    pendingBits (xs ++ ys) = pendingBits xs ++ pendingBits ys := by
  simp [pendingBits]

theorem phase_zero (p : Nat) (hp : 0 < p) : phase p 0 = 4 := by
  unfold phase
  simp only [Nat.mul_zero, Nat.sub_zero]
  rw [Nat.add_mod, Nat.mod_self]
  simp [Nat.mod_eq_of_lt (by omega : 4 < 20 * p)]

theorem phase_positive (p m : Nat) (hm : 0 < m) (hmp : m < p) :
    phase p m = 20 * (p - m) + 4 := by
  unfold phase
  have heq : 20*p - 20*m = 20*(p-m) := by omega
  rw [heq, Nat.mod_eq_of_lt (by omega)]

theorem phase_advance (p m : Nat) (hp : 0 < p) (hm : m < p) :
    (phase p ((m+1) % p) + 20) % (20*p) = phase p m := by
  by_cases hw : m + 1 = p
  · have hn : (m+1) % p = 0 := by rw [hw, Nat.mod_self]
    rw [hn, phase_zero p hp]
    by_cases hz : m = 0
    · subst m
      have : p = 1 := by omega
      subst p
      decide
    · rw [phase_positive p m (by omega) hm]
      have heq : 20 * (p-m) + 4 = 24 := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
  · have hn : (m+1) % p = m+1 := Nat.mod_eq_of_lt (by omega)
    rw [hn, phase_positive p (m+1) (by omega) (by omega)]
    by_cases hz : m = 0
    · subst m
      rw [phase_zero p hp]
      have heq : 20 * (p - 1) + 4 + 20 = 20*p+4 := by omega
      rw [heq, Nat.add_mod, Nat.mod_self]
      simp [Nat.mod_eq_of_lt (by omega : 4 < 20*p)]
    · rw [phase_positive p m (by omega) hm]
      have heq : 20 * (p-(m+1)) + 4 + 20 = 20*(p-m)+4 := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]

/-- Exact traversal of an ordinary physical object with a nonempty residual.
    All sample, alignment, and next-unit preservation assumptions are explicit. -/
theorem ordinary_sampled_transition (p m count spill : Nat) (u obj old row out : List Sym)
    (hp : 0 < p) (hm : m < p) (hcount : 0 < count)
    (hlo : (count-1)*(20*p) < obj.length)
    (hhi : obj.length ≤ count*(20*p))
    (halign : count*(20*p) = obj.length+spill)
    (hcapacity : 20*p-1 ≤ count-1)
    (hnonempty : 1 ≤ u.length)
    (hrow : row.length = count)
    (hsample : ∀ k, k < count → obj[k*(20*p)]? = row[k]?)
    (hspill : spill ≤ old.length)
    (hout : emit u row = out) :
    fifoRun (20*p) (binaryProduction u) count (obj ++ old)
      (old.drop spill ++ out) ∧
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
  simp only [List.drop_append, Nat.sub_eq_zero_of_le hspill, List.drop_zero,
    List.append_assoc, hemit] at hr
  constructor
  · simpa only [← List.append_assoc, hword] using hr
  · exact phase_advance p m hp hm


/-- Conditional ordinary step preserves the actual finite-unit representation:
    the remaining units precede all newly emitted units in physical FIFO order. -/
theorem ordinary_represented_successor (p m count : Nat)
    (u obj row : List Sym) (first : Pending) (rest added : List Pending)
    (hp : 0 < p) (hm : m < p) (hcount : 0 < count)
    (hlo : (count-1)*(20*p) < obj.length)
    (hhi : obj.length ≤ count*(20*p))
    (halign : count*(20*p) = obj.length + phase p ((m+1)%p))
    (hcapacity : 20*p-1 ≤ count-1) (hnonempty : 1 ≤ u.length)
    (hrow : row.length = count)
    (hsample : ∀ k, k < count → obj[k*(20*p)]? = row[k]?)
    (hfirst : phase p ((m+1)%p) < (unitWord u p first).length)
    (hout : emit u row = pendingWord u p added) :
    ∃ final, fifoRun (20*p) (binaryProduction u) count
      (obj ++ pendingWord u p (first :: rest)) final ∧
      represents u p ((m+1)%p) (pendingBits (first :: rest ++ added)) final := by
  have hspill : phase p ((m+1)%p) ≤ (pendingWord u p (first :: rest)).length := by
    simp only [pendingWord, List.flatMap_cons, List.length_append]
    omega
  obtain ⟨hr, _⟩ := ordinary_sampled_transition p m count (phase p ((m+1)%p))
    u obj (pendingWord u p (first :: rest)) row (pendingWord u p added)
    hp hm hcount hlo hhi halign hcapacity hnonempty hrow hsample hspill hout
  refine ⟨_, hr, first, rest ++ added, rfl, hfirst, ?_⟩
  change _ = (pendingWord u p ((first :: rest) ++ added)).drop _
  rw [pendingWord_append, List.drop_append, Nat.sub_eq_zero_of_le hspill]
  simp


-- The primitive short object expands to the corresponding actual object.
theorem emit_neary_short (u : List Sym) (a : Nat) :
    emit u (List.replicate a .b ++ [.c] ++ List.replicate (20-a) .b) =
      nearyBlock u a := by
  unfold emit nearyBlock
  simp [List.flatMap_append, List.flatMap_replicate]

-- A legal chunk traversal preserves the complete old suffix ahead of output.
theorem fifo_suffix_preserved {α : Type} (β : Nat) (prod : α → List α)
    (cs : List (α × List α)) (old extra : List α)
    (hsize : ∀ c ∈ cs, (chunk c).length = β) :
    fifoRun β prod cs.length (chunkWord cs ++ (old ++ extra))
      (old ++ (extra ++ chunkOutput prod cs)) := by
  simpa [List.append_assoc] using fifo_chunks β prod cs (old ++ extra) hsize

-- Entry length arithmetic for the original 20-overhead blocks.
theorem nearyBlock_length (u : List Sym) (a : Nat) (ha : a ≤ 20) :
    (nearyBlock u a).length = u.length + 20 := by
  simp [nearyBlock]
  omega

/-- Length and spill geometry of a 20-overhead ordinary block. -/
theorem neary_block_geometry (p m s a : Nat) (u : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 1 ≤ s) (ha : a ≤ 20)
    (hu : u.length = s*(20*p)) :
    let count := s + (if m = 0 then 1 else 0)
    let obj := (nearyBlock u a).drop (phase p m)
    (count-1)*(20*p) < obj.length ∧ obj.length ≤ count*(20*p) ∧
    count*(20*p) = obj.length + phase p ((m+1)%p) := by
  dsimp only
  have hb : (nearyBlock u a).length = s*(20*p)+20 := by
    rw [nearyBlock_length u a ha, hu]
  have hpβ : 0 < 20*p := by omega
  by_cases hm0 : m = 0
  · subst m
    rw [phase_zero p hp]
    have hnext : phase p ((0+1)%p) = 20*p-16 := by
      by_cases hp1 : p = 1
      · subst p; decide
      · rw [Nat.mod_eq_of_lt (by omega : 1 < p), phase_positive p 1 (by omega) (by omega)]
        have : 20*(p-1) + 4 = 20*p-16 := by omega
        exact this
    rw [hnext]
    simp only [ite_true, Nat.add_sub_cancel, List.length_drop, hb]
    have hmul : (s+1)*(20*p) = s*(20*p)+20*p := by rw [Nat.add_mul, Nat.one_mul]
    have hle : 20*p ≤ s*(20*p) := by
      simpa using Nat.mul_le_mul_right (20*p) hs
    omega
  · have hphase := phase_positive p m (by omega) hm
    have hnext : phase p ((m+1)%p) = 20*(p-m)-16 := by
      by_cases hw : m+1 = p
      · rw [hw, Nat.mod_self, phase_zero p hp]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : m+1 < p), phase_positive p (m+1) (by omega) (by omega)]
        omega
    rw [hphase, hnext]
    simp only [hm0, ite_false, Nat.add_zero, List.length_drop, hb]
    have hmulp : s*(20*p) = (s-1)*(20*p) + 20*p := by
      have h := congrArg (fun x => x*(20*p)) (Nat.sub_add_cancel hs)
      simpa [Nat.add_mul] using h.symm
    omega


-- Corrected m=0 epsilon/zero output: the omitted first b is restored by
-- the leading sample. The repeated short objects become actual blocks.
theorem emit_wrap_padding (u : List Sym) (p t : Nat) :
    emit u ((List.replicate p (List.replicate 8 .b ++ [.c] ++ List.replicate 12 .b)).flatten ++
      List.replicate t .c) =
    (List.replicate p (nearyBlock u 8)).flatten ++ (List.replicate t u).flatten := by
  have h : emit u ((List.replicate p (List.replicate 8 .b ++ [.c] ++
        List.replicate 12 .b)).flatten) =
      (List.replicate p (nearyBlock u 8)).flatten := by
    induction p with
    | zero => simp [emit]
    | succ p ih =>
      simp only [List.replicate_succ, List.flatten_cons, emit, List.flatMap_append] at *
      simp [nearyBlock] at *
      rw [ih]
  simp only [emit, List.flatMap_append]
  rw [← show emit u _ = _ from h]
  simp [emit, List.flatMap_replicate]

-- For U beginning c, the suggested c^s empty wrap row emits b U^s,
-- which cannot itself be a concatenation of the allowed FIFO units.
theorem empty_wrap_output_not_units (t tail : List Sym) (p s : Nat)
    (hp : 0 < p) (hs : 0 < s) (us : List Pending) :
    Sym.b :: (List.replicate s (Sym.c :: t)).flatten ++ tail ≠
      pendingWord (Sym.c :: t) p us := by
  cases s with
  | zero => omega
  | succ s =>
    cases us with
    | nil => simp [pendingWord]
    | cons x xs =>
      cases x with
      | neutral => simp [pendingWord, unitWord]
      | bit v => cases v <;> simp [pendingWord, unitWord, nearyBlock, List.replicate_succ]
      | padding =>
        cases p with
        | zero => omega
        | succ p => simp [pendingWord, unitWord, nearyBlock, List.replicate_succ]

inductive sourcePath {σ : Type} (next : σ → σ → Prop) : σ → σ → Prop
  | refl (c) : sourcePath next c c
  | tail {a b c} : sourcePath next a b → next b c → sourcePath next a c

-- A conditional simulation can be composed without resetting the physical cut.
-- Positivity rules out an infinite source run represented by zero tag steps.
theorem fifo_simulation_iterate {σ : Type} (β : Nat) (prod : Sym → List Sym)
    (next : σ → σ → Prop) (rep : σ → List Sym → Prop)
    (step : ∀ c d w, next c d → rep c w →
      ∃ k v, 0 < k ∧ fifoRun β prod k w v ∧ rep d v)
    {c d : σ} {w : List Sym}
    (path : sourcePath next c d) (hw : rep c w) :
    ∃ k v, fifoRun β prod k w v ∧ rep d v := by
  induction path with
  | refl => exact ⟨0, w, fifoRun.zero _, hw⟩
  | @tail b c path edge ih =>
    obtain ⟨k, v, run, hv⟩ := ih
    obtain ⟨j, z, _, run', hz⟩ := step b c v edge hv
    exact ⟨k+j, z, fifoRun_append β prod run run', hz⟩

#print axioms neary_block_geometry
#print axioms ordinary_represented_successor
#print axioms ordinary_sampled_transition
#print axioms initial_suffix_samples
#print axioms initial_completion_b
#print axioms sampled_self_funded
#print axioms physical_chunks
#print axioms fifoRun_append
#print axioms fifo_output_lower
#print axioms fifo_suffix_preserved
#print axioms nearyBlock_length
#print axioms emit_wrap_padding
#print axioms fifoStep_tagStep
#print axioms phase_zero
#print axioms phase_positive
#print axioms phase_advance
#print axioms emit_neary_short
#print axioms empty_wrap_output_not_units
#print axioms pendingWord_append
#print axioms pendingBits_append
#print axioms fifo_chunks
#print axioms fifo_crossing
#print axioms fifo_self_funded
#print axioms fifo_simulation_iterate
#print axioms repaired_halt_emission
#print axioms repaired_halt_track_length
#print axioms effective_size
#print axioms positive_short_multiple
#print axioms tagStep_ends_b
#print axioms literal_halt_track_length
#print axioms tagStep_nonempty
#print axioms tagStep_long
#print axioms tagStep_length
#print axioms dead_zero_head
#print axioms solution_starts_A
#print axioms unintended_terminal_step_20
#print axioms dead_zero_residual_20
#print axioms wrong_terminal_dead_2
#print axioms terminal_drain_2
end NearyPCP4
