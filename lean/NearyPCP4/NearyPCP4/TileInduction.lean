import NearyPCP4.TileCompleteness
import NearyPCP4.BoundaryInvariant

/-! Literal tile transitions and FIFO induction. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.TileInduction
open NearyPCP4 NearyPCP4.TileCompleteness

/-- A nonempty post-deletion suffix, including its final b: b read. -/
theorem b_residual_long (β : Nat) (m x z : List Sym)
    (hx : x.length = β-2) (hβ : 2 ≤ β) :
    top β m (1 :: deletions x) ++ residual β (z ++ [.b]) =
      residual β ((.b :: x) ++ [.b] ++ z) ++ bot β m (1 :: deletions x) := by
  have h := b_control β m x (B β ++ encode β z ++ [true] ++ Z (β-1)) hx hβ
  have hz : Z (β-1) ++ [false] = Z β := by
    change List.replicate (β-1) false ++ [false] = List.replicate β false
    rw [← List.replicate_succ']
    congr 1
    omega
  simpa [residual, encode, code, B, List.flatMap_append, List.append_assoc, ← hz] using h

/-- Exact deletion length: the boundary b is also the final b. -/
theorem b_residual_exact (β : Nat) (m x : List Sym)
    (hx : x.length = β-2) (hβ : 2 ≤ β) :
    top β m (1 :: deletions x) ++ residual β [] =
      residual β (.b :: x) ++ bot β m (1 :: deletions x) := by
  have h := b_control β m x ([true] ++ Z (β-1)) hx hβ
  have hz : Z (β-1) ++ [false] = Z β := by
    change List.replicate (β-1) false ++ [false] = List.replicate β false
    rw [← List.replicate_succ']
    congr 1
    omega
  simpa [residual, encode, code, B, List.flatMap_append, List.append_assoc, ← hz] using h

/-- A nonempty post-deletion suffix, including its final b: c read. -/
theorem c_residual_long (β : Nat) (m x z : List Sym)
    (hx : x.length = β-2) (hβ : 2 ≤ β) :
    top β m (3 :: 0 :: deletions x) ++ residual β (z ++ [.b, .c] ++ m) =
      residual β ((.c :: x) ++ [.b] ++ z) ++ bot β m (3 :: 0 :: deletions x) := by
  have h := c_control β m x (B β ++ encode β z ++ [true] ++ Z (β-1)) hx hβ
  have hz : Z (β-1) ++ [false] = Z β := by
    change List.replicate (β-1) false ++ [false] = List.replicate β false
    rw [← List.replicate_succ']
    congr 1
    omega
  simpa [residual, encode, code, B, List.flatMap_append, List.append_assoc, ← hz] using h

/-- Exact deletion length: c read appends the whole c-middle-b production. -/
theorem c_residual_exact (β : Nat) (m x : List Sym)
    (hx : x.length = β-2) (hβ : 2 ≤ β) :
    top β m (3 :: 0 :: deletions x) ++ residual β (.c :: m) =
      residual β (.c :: x) ++ bot β m (3 :: 0 :: deletions x) := by
  have h := c_control β m x ([true] ++ Z (β-1)) hx hβ
  have hz : Z (β-1) ++ [false] = Z β := by
    change List.replicate (β-1) false ++ [false] = List.replicate β false
    rw [← List.replicate_succ']
    congr 1
    omega
  simpa [residual, encode, code, B, List.flatMap_append, List.append_assoc, ← hz] using h

/-- A legal queue with b at the deletion boundary splits into the read
symbol, β−2 deleted letters, the boundary b, and the surviving suffix. -/
theorem boundary_split (β : Nat) (w : List Sym) (hβ : 2 ≤ β)
    (len : β ≤ w.length) (boundary : w[β-1]? = some .b) :
    ∃ a x y, x.length = β-2 ∧ w = (a :: x) ++ [.b] ++ y := by
  cases w with
  | nil => simp at len; omega
  | cons a rest =>
    have hr : β-2 < rest.length := by simp only [List.length_cons] at len; omega
    have hb : rest[β-2] = Sym.b := by
      have eq : (a :: rest)[β-1]? = rest[β-2]? := by
        have he : β-1 = (β-2)+1 := by omega
        simp [he]
      rw [eq] at boundary
      exact (List.getElem?_eq_some_iff.mp boundary).choose_spec
    refine ⟨a, rest.take (β-2), rest.drop (β-1), ?_, ?_⟩
    · simp [List.length_take, Nat.min_eq_left (by omega : β-2 ≤ rest.length)]
    · have h := List.take_append_drop (β-2) rest
      rw [List.drop_eq_getElem_cons hr, hb] at h
      have he : β-2+1 = β-1 := by omega
      rw [he] at h
      simpa using congrArg (List.cons a) h.symm

/-- The literal PCP indices for one legal FIFO step at a b boundary. -/
theorem fifo_step_residual (β : Nat) (m w v : List Sym) (hβ : 2 ≤ β)
    (ends : ∃ q, w = q ++ [.b]) (boundary : w[β-1]? = some .b)
    (step : fifoStep β (binaryProduction (Sym.c :: m ++ [Sym.b])) w v) :
    ∃ q r js, w = q ++ [.b] ∧ v = r ++ [.b] ∧
      top β m js ++ residual β r = residual β q ++ bot β m js := by
  obtain ⟨a, rest, hw, len, hv⟩ := step
  obtain ⟨a', x, y, hx, hs⟩ := boundary_split β w hβ len boundary
  have ha : a = a' := by rw [hs] at hw; cases hw; rfl
  subst a'
  have drop : w.drop β = y := by
    have hl : ((a :: x) ++ [Sym.b]).length = β := by simp [hx]; omega
    -- regroup at the deletion boundary
    have eq : (a :: x) ++ [.b] ++ y = ((a :: x) ++ [.b]) ++ y := by simp [List.append_assoc]
    rw [eq] at hs
    rw [hs, List.drop_append, hl]
    simp [hx]; omega
  have vform : v = y ++ binaryProduction (Sym.c :: m ++ [Sym.b]) a := by rw [hv, drop]
  cases y with
  | nil =>
    cases a with
    | b =>
      refine ⟨.b :: x, [], 1 :: deletions x, ?_, ?_, b_residual_exact β m x hx hβ⟩
      · simpa using hs
      · simpa [binaryProduction] using vform
    | c =>
      refine ⟨.c :: x, .c :: m, 3 :: 0 :: deletions x, ?_, ?_, c_residual_exact β m x hx hβ⟩
      · simpa using hs
      · simpa [binaryProduction] using vform
  | cons b ys =>
    have yend : ∃ z, b :: ys = z ++ [.b] := by
      have he : w.getLast? = some .b := by obtain ⟨q, eq⟩ := ends; rw [eq]; simp
      have hxw : w = ((a :: x) ++ [Sym.b]) ++ (b :: ys) := by simpa [List.append_assoc] using hs
      rw [hxw, List.getLast?_append] at he
      have he' : (b :: ys).getLast? = some .b := by simpa using he
      exact List.getLast?_eq_some_iff.mp he'
    obtain ⟨z, yz⟩ := yend
    rw [yz] at hs vform
    cases a with
    | b =>
      refine ⟨(.b :: x) ++ [.b] ++ z, z ++ [.b], 1 :: deletions x, ?_, ?_, b_residual_long β m x z hx hβ⟩
      · simpa [List.append_assoc] using hs
      · simpa [binaryProduction, List.append_assoc] using vform
    | c =>
      refine ⟨(.c :: x) ++ [.b] ++ z, z ++ [.b, .c] ++ m, 3 :: 0 :: deletions x, ?_, ?_, c_residual_long β m x z hx hβ⟩
      · simpa [List.append_assoc] using hs
      · simpa [binaryProduction, List.append_assoc] using vform

/-- Induction over the actual finite FIFO execution. Boundary is required only
for reachable live states; no representation hypothesis is assumed for them. -/
theorem fifo_run_residual (β : Nat) (m : List Sym) (hβ : 2 ≤ β)
    {n : Nat} {w v : List Sym}
    (run : fifoRun β (binaryProduction (Sym.c :: m ++ [Sym.b])) n w v)
    (ends : ∃ q, w = q ++ [.b])
    (boundary : ∀ j z, fifoRun β (binaryProduction (Sym.c :: m ++ [Sym.b])) j w z →
      β ≤ z.length → z[β-1]? = some .b) :
    ∀ q is, w = q ++ [.b] → NearyPCP4.TileCompleteness.represents β m is (residual β q) →
      ∃ r js, v = r ++ [.b] ∧ NearyPCP4.TileCompleteness.represents β m (is ++ js) (residual β r) := by
  induction run with
  | zero =>
    intro q is eq rep
    exact ⟨q, [], eq, by simpa using rep⟩
  | @cons n w mid v st tail ih =>
    intro q is eq rep
    obtain ⟨a, rest, he, hl, hn⟩ := st
    have bound : w[β-1]? = some .b := boundary 0 w (fifoRun.zero w) hl
    obtain ⟨q', r, js, hq, hr, trans⟩ := fifo_step_residual β m w mid hβ ends bound ⟨a, rest, he, hl, hn⟩
    have qe : q = q' := by
      have e : q ++ [Sym.b] = q' ++ [Sym.b] := eq.symm.trans hq
      exact List.append_cancel_right e
    subst q'
    have next : NearyPCP4.TileCompleteness.represents β m (is ++ js) (residual β r) :=
      represents_append β m is js _ _ rep trans
    have bb : ∀ j z, fifoRun β (binaryProduction (Sym.c :: m ++ [Sym.b])) j mid z →
        β ≤ z.length → z[β-1]? = some .b := by
      intro j z rz hz
      exact boundary (j+1) z (fifoRun.cons ⟨a, rest, he, hl, hn⟩ rz) hz
    obtain ⟨r', ks, hv, hr'⟩ := ih ⟨r, hr⟩ bb r (is ++ js) hr next
    exact ⟨r', js ++ ks, hv, by simpa [List.append_assoc] using hr'⟩

/-- Table 1 begins with c, ends with b, and has b at the startup
boundary. These are proved from the interleaved rows, not assumed. -/
theorem table_word_endpoints (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4) :
    ∃ m, Table1.word p s h seed app = .c :: m ++ [.b] ∧
      (Table1.word p s h seed app)[20*p-1]? = some .b := by
  let u := Table1.word p s h seed app
  have row := Table1.inputRow_length (20*p) s seed (by omega) hseed (by omega)
  have first : u[0]? = some .c := by
    have z := Table1.word_track_sample p s h 0 0 seed app hp (by omega) (by omega) (by simpa [Table1.track_input] using row)
    simpa [u, Table1.track_input, Table1.inputRow] using z
  have last : u.getLast? = some .b := by
    have hm : (s*(20*p)-1)%2 = 1 := by
      have he : (s*(20*p))%2 = 0 := by simp [Nat.mul_mod]
      have hh : 0 < s*(20*p) := Nat.mul_pos (by omega) (by omega)
      omega
    have ht := Table1.word_oddClean p s h seed app hp (s*(20*p)-1)
      (by rw [Table1.word_length]; have hh : 0 < s*(20*p) := Nat.mul_pos (by omega) (by omega); omega) hm
    have he : u.length-1 = s*(20*p)-1 := by simp [u, Table1.word_length]
    rw [← he] at ht
    simpa [List.getLast?_eq_getElem?] using ht
  obtain ⟨pre, ep⟩ := List.getLast?_eq_some_iff.mp last
  cases pre with
  | nil => simp [ep] at first
  | cons a m =>
    have ea : a = Sym.c := by simpa [ep] using first
    subst a
    refine ⟨m, ep, ?_⟩
    apply Table1.word_oddClean p s h seed app hp
    · rw [Table1.word_length]
      have mul : 20*p ≤ s*(20*p) := by simpa using Nat.mul_le_mul_right (20*p) (show 1 ≤ s by omega)
      omega
    · have : (20*p)%2 = 0 := by simp [Nat.mul_mod]
      omega

/-- Startup and any finite boundary-respecting execution reaching the exact
all-b queue yield an ordinary nonempty match. -/
theorem exact_drain_solution (β : Nat) (m : List Sym) (hβ : 2 ≤ β)
    (length0 : β + 1 ≤ (Sym.c :: m ++ [Sym.b]).length)
    (boundary0 : (Sym.c :: m ++ [Sym.b])[β-1]? = some .b)
    (n : Nat) (run : fifoRun β (binaryProduction (Sym.c :: m ++ [Sym.b])) n
      ((Sym.c :: m ++ [Sym.b]).drop β) (List.replicate (β-1) .b))
    (boundary : ∀ j z, fifoRun β (binaryProduction (Sym.c :: m ++ [Sym.b])) j
      ((Sym.c :: m ++ [Sym.b]).drop β) z → β ≤ z.length → z[β-1]? = some .b) :
    ∃ is, solution β m is := by
  have len : β ≤ (Sym.c :: m).length := by simp at length0 ⊢; omega
  have bound : (Sym.c :: m)[β-1]? = some .b := by
    rw [List.getElem?_append_left (by omega : β-1 < (Sym.c :: m).length)] at boundary0
    exact boundary0
  obtain ⟨a, x, y, hx, hs⟩ := boundary_split β (Sym.c :: m) hβ len bound
  have ea : a = Sym.c := by cases a <;> simp_all
  subst a
  have em : m = x ++ [.b] ++ y := by
    simpa using congrArg List.tail hs
  have start := startup_initial β x y hx hβ
  have initialeq : (Sym.c :: m ++ [Sym.b]).drop β = y ++ [.b] := by
    have he := start.1
    simpa [initial, ← em] using he
  rw [initialeq] at run boundary
  have rep : NearyPCP4.TileCompleteness.represents β m (0 :: deletions x) (residual β y) := by
    simpa [← em] using start.2
  obtain ⟨r, js, final, re⟩ := fifo_run_residual β m hβ run ⟨y, rfl⟩ boundary y _ rfl rep
  have r_eq : r = List.replicate (β-2) Sym.b := by
    have he : List.replicate (β-1) Sym.b = List.replicate (β-2) Sym.b ++ [.b] := by
      rw [← List.replicate_succ']
      congr 1
      omega
    exact List.append_cancel_right (final.symm.trans he)
  subst r
  exact ⟨_, terminal_solution β m _ hβ re⟩

#print axioms table_word_endpoints
#print axioms exact_drain_solution
#print axioms boundary_split
#print axioms fifo_step_residual
#print axioms fifo_run_residual
#print axioms b_residual_long
#print axioms b_residual_exact
#print axioms c_residual_long
#print axioms c_residual_exact
end NearyPCP4.TileInduction
