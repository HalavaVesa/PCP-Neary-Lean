import NearyPCP4.ResidualTraversal

/-! Physical boundary facts for the corrected table. This module does not
claim coverage of the complete computation. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.Table1
open NearyPCP4

def OddClean (w : List Sym) : Prop :=
  ∀ i, i < w.length → i % 2 = 1 → w[i]? = some .b

theorem odd_track_b (p s h i j : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hi : i < 20*p) (hmod : i % 2 = 1) (hj : j < s) :
    (word p s h seed app)[j*(20*p)+i]? = some Sym.b := by
  have hi0 : i ≠ 0 := by omega
  have h4 : i % 20 ≠ 4 := by omega
  have h8 : i % 20 ≠ 8 := by omega
  have h12 : i % 20 ≠ 12 := by omega
  have h16 : i % 20 ≠ 16 := by omega
  have ht : track p s h seed app i = List.replicate s .b := by
    simp [track, hi0, h4, h8, h12, h16]
  have he := word_track_sample p s h i j seed app hp hi hj (by rw [ht]; simp)
  simpa [ht, List.getElem?_replicate, hj] using he

theorem word_oddClean (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) : OddClean (word p s h seed app) := by
  intro i hi hm
  let β := 20*p
  have hb : 0 < β := by dsimp [β]; omega
  have hi' : i < s*β := by simpa [word_length, β] using hi
  have hβ2 : 2 ∣ β := by dsimp [β]; exact ⟨10*p, by omega⟩
  have hm' : (i%β)%2 = 1 := by rw [Nat.mod_mod_of_dvd i hβ2]; exact hm
  have hj : i/β < s := (Nat.div_lt_iff_lt_mul hb).2 hi'
  have pos : (i/β)*β+i%β = i := by
    simpa [Nat.mul_comm] using Nat.div_add_mod i β
  rw [← pos]
  exact odd_track_b p s h (i%β) (i/β) seed app hp (Nat.mod_lt _ hb) hm' hj

/-- Before the original FIFO input is exhausted, each boundary is located in
that input, regardless of the productions accumulated behind it. -/
theorem boundary_in_old_input (β : Nat) (u w v : List Sym) (n : Nat)
    (heven : β % 2 = 0) (hpos : 0 < β) (clean : OddClean w)
    (run : fifoRun β (binaryProduction u) n w v)
    (hcovered : (n+1)*β ≤ w.length) : v[β-1]? = some .b := by
  have he : (n+1)*β = n*β+β := by simp [Nat.add_mul]
  obtain ⟨out, hv⟩ := fifo_run_suffix β u run
  rw [hv, List.getElem?_append_left]
  · rw [List.getElem?_drop]
    apply clean
    · omega
    · have : (n*β)%2 = 0 := by simp [Nat.mul_mod, heven]
      omega
  · simp only [List.length_drop]
    have he : (n+1)*β = n*β+β := by simp [Nat.add_mul]
    omega

/-- The first s-1 physical startup configurations have a b at the boundary. -/
theorem startup_boundary_before_completion (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (n : Nat) (hp : 0 < p) (hn : n < s-1)
    {v : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) v) : v[20*p-1]? = some .b := by
  apply boundary_in_old_input (20*p) _ _ _ n (by simp [Nat.mul_mod]) (by omega) ?_ run ?_
  · intro i hi hm
    rw [List.getElem?_drop]
    apply word_oddClean p s h seed app hp
    · simp only [List.length_drop] at hi
      omega
    · have : (20*p)%2 = 0 := by simp [Nat.mul_mod]
      omega
  · rw [List.length_drop, word_length]
    have hmul : (n+1)*(20*p) ≤ (s-1)*(20*p) := Nat.mul_le_mul_right _ (by omega)
    have he : s*(20*p) = (s-1)*(20*p) + 20*p := by
      have : s = (s-1)+1 := by omega
      calc
        s*(20*p) = ((s-1)+1)*(20*p) := congrArg (fun x => x*(20*p)) this
        _ = (s-1)*(20*p) + 20*p := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Concatenating an even-aligned clean suffix preserves odd cleanliness. -/
theorem oddClean_append_even (x y : List Sym) (hx : OddClean x) (hy : OddClean y)
    (he : x.length % 2 = 0) : OddClean (x ++ y) := by
  intro i hi hm
  by_cases h : i < x.length
  · rw [List.getElem?_append_left h]
    exact hx i h hm
  · have hl : x.length ≤ i := by omega
    rw [List.getElem?_append_right hl]
    apply hy (i-x.length) (by simp only [List.length_append] at hi; omega)
    omega

theorem oddClean_append_b (x : List Sym) (hx : OddClean x) : OddClean (x ++ [.b]) := by
  intro i hi hm
  by_cases h : i < x.length
  · rw [List.getElem?_append_left h]
    exact hx i h hm
  · have hl : x.length ≤ i := by omega
    rw [List.getElem?_append_right hl]
    have eq : i-x.length = 0 := by simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
    simp [eq]

theorem oddClean_drop_even (x : List Sym) (d : Nat) (hx : OddClean x)
    (he : d % 2 = 0) : OddClean (x.drop d) := by
  intro i hi hm
  rw [List.getElem?_drop]
  apply hx (d+i)
  · simp only [List.length_drop] at hi; omega
  · omega

/-- The extra condition is an alignment condition on c-productions, not a
consequence of the odd positions of U alone. -/
theorem oddClean_step (β : Nat) (u w v : List Sym) (hβ : β % 2 = 0)
    (hu : OddClean u) (hw : OddClean w)
    (align : w.head? = some .c → (w.drop β).length % 2 = 0)
    (step : fifoStep β (binaryProduction u) w v) : OddClean v := by
  obtain ⟨a, rest, eq, len, next⟩ := step
  rw [next]
  have old : OddClean (w.drop β) := oddClean_drop_even w β hw hβ
  cases a with
  | b => simpa [binaryProduction] using oddClean_append_b (w.drop β) old
  | c =>
    have hd : w.head? = some Sym.c := by rw [eq]; rfl
    simpa [binaryProduction] using oddClean_append_even (w.drop β) u old hu (align hd)

/-- Odd cleanliness implies the desired physical boundary whenever it exists. -/
theorem oddClean_boundary (β : Nat) (w : List Sym) (hβ : β % 2 = 0)
    (hpos : 0 < β) (len : β ≤ w.length) (clean : OddClean w) :
    w[β-1]? = some .b := clean _ (by omega) (by omega)

/-- Conditional induction isolates the remaining reachable alignment premise. -/
theorem oddClean_run_of_c_alignment (β : Nat) (u w v : List Sym) (n : Nat)
    (hβ : β % 2 = 0) (hu : OddClean u) (hw : OddClean w)
    (run : fifoRun β (binaryProduction u) n w v)
    (alignment : ∀ j x, j < n → fifoRun β (binaryProduction u) j w x →
      x.head? = some .c → (x.drop β).length % 2 = 0) : OddClean v := by
  induction run with
  | zero => exact hw
  | @cons n w mid v step tail ih =>
    have first : fifoRun β (binaryProduction u) 0 w w := fifoRun.zero _
    have hm := oddClean_step β u w mid hβ hu hw (alignment 0 w (by omega) first) step
    apply ih hm
    intro j x hj r hx
    have start : fifoRun β (binaryProduction u) (j+1) w x := fifoRun.cons step r
    exact alignment (j+1) x (by omega) start hx

/-- All b-sampled cleanup steps preserve odd cleanliness, and hence the
boundary, including intermediate physical steps. -/
theorem shifted_cleanup_boundary (β : Nat) (u w v : List Sym) (n : Nat)
    (hβ : 0 < β) (hmod : β % 4 = 0) (hu : OddClean u) (odd : OddClean w)
    (samples : ∀ k, k*β < w.length → w[k*β]? = some .b)
    (run : fifoRun β (binaryProduction u) n w v) (len : β ≤ v.length) :
    v[β-1]? = some .b := by
  have heven : β % 2 = 0 := by omega
  have allalign : ∀ j x, j < n → fifoRun β (binaryProduction u) j w x →
      x.head? = some .c → (x.drop β).length % 2 = 0 := by
    intro j x hj r hc
    have cover := fifoRun_prefix β (binaryProduction u) r run (by omega)
    have positive : 0 < n-j := by omega
    cases hn : n-j with
    | zero => omega
    | succ z =>
      rw [hn] at cover
      cases cover with
      | cons st tail =>
        obtain ⟨a, rest, eq, xl, nxt⟩ := st
        obtain ⟨out, ex, allb⟩ := shifted_run_suffix β u hβ hmod r samples
        have hx : x[0]? = some .b := by
          by_cases old : j*β < w.length
          · rw [ex, List.getElem?_append_left]
            · rw [List.getElem?_drop]
              simpa using samples j old
            · simp [List.length_drop]; omega
          · have empt : w.drop (j*β) = [] := List.drop_eq_nil_of_le (by omega)
            rw [ex, empt] at eq
            simp only [List.nil_append] at eq
            have mem : a ∈ out := by rw [eq]; simp
            rw [ex, empt, eq]; simp [allb a mem]
        have head : x.head? = some .b := by
          cases x with
          | nil => simp at hx
          | cons a bs => simpa using hx
        rw [hc] at head
        contradiction
  exact oddClean_boundary β v heven hβ len
    (oddClean_run_of_c_alignment β u w v n heven hu odd run allalign)

theorem oddClean_replicate_b (n : Nat) : OddClean (List.replicate n .b) := by
  intro i hi hm
  have hi' : i < n := by simpa using hi
  simp [hi']

theorem atom_word_oddClean (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (a : Atom) : OddClean (atomWord (word p s h seed app) a) := by
  have hw := word_oddClean p s h seed app hp
  have hu : (word p s h seed app).length % 2 = 0 := by
    rw [word_length, Nat.mul_mod]
    simp [Nat.mul_mod]
  have block (a : Nat) (ha : a % 2 = 0) : OddClean (nearyBlock (word p s h seed app) a) := by
    unfold nearyBlock
    rw [List.append_assoc]
    apply oddClean_append_even _ _ (oddClean_replicate_b a) ?_ (by simpa using ha)
    exact oddClean_append_even _ _ hw (oddClean_replicate_b _) hu
  cases a with
  | neutral => exact hw
  | epsilon => exact block 8 (by decide)
  | bit b => cases b <;> exact block _ (by decide)

theorem atomQueue_oddClean (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (xs : List Atom) : OddClean (atomQueue (word p s h seed app) xs) := by
  induction xs with
  | nil => intro i hi; simp [atomQueue] at hi
  | cons a xs ih =>
    change OddClean (atomWord (word p s h seed app) a ++ atomQueue (word p s h seed app) xs)
    apply oddClean_append_even _ _ (atom_word_oddClean p s h seed app hp a) ih
    have hm := atom_word_length_mod_four p s h seed app a
    omega

theorem units_oddClean (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (n : Nat) (out : List Atom) :
    OddClean ((List.replicate n (word p s h seed app)).flatten ++
      atomQueue (word p s h seed app) out) := by
  induction n with
  | zero => simpa using atomQueue_oddClean p s h seed app hp out
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    exact oddClean_append_even _ _ (word_oddClean p s h seed app hp) ih (by
      rw [word_length, Nat.mul_mod]; simp [Nat.mul_mod])

/-- Shifted endpoint and every subsequent physical cleanup step satisfy the
boundary, independently of how that endpoint was reached. -/
theorem marker_cleanup_boundary (p s h q : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hq : q < p) (out : List Atom)
    (n : Nat) {v : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten) ++
        atomQueue (word p s h seed app) out).drop (phase p q)) v)
    (len : 20*p ≤ v.length) : v[20*p-1]? = some .b := by
  let u := word p s h seed app
  let base := (List.replicate (s-2) u).flatten ++ atomQueue u out
  have cut := marker_cut_exact p q base hp hq
  have id : ((([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten) ++ atomQueue u out).drop (phase p q)) =
      base.drop (phase p q-2) := by simpa [base, List.append_assoc] using cut.1
  have hc : OddClean base := units_oddClean p s h seed app hp (s-2) out
  have he : (phase p q-2)%2 = 0 := by omega
  have odd := oddClean_drop_even base _ hc he
  have samples := marker_endpoint_samples_b p s h q seed app hp hq out
  apply shifted_cleanup_boundary (20*p) u _ v n (by omega) (by simp [Nat.mul_mod])
    (word_oddClean p s h seed app hp) ?_ samples run len
  rw [id]
  exact odd

/-- Conditional reduction of the entire boundary problem to c-append
alignment on strictly earlier physical states. No reachability alignment is
asserted by this theorem. -/
theorem table_boundary_of_c_alignment (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (n : Nat) {v : List Sym}
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) v)
    (align : ∀ j x, j < n →
      fifoRun (20*p) (binaryProduction (word p s h seed app)) j
        ((word p s h seed app).drop (20*p)) x →
      x.head? = some .c → (x.drop (20*p)).length % 2 = 0)
    (len : 20*p ≤ v.length) : v[20*p-1]? = some .b := by
  have heven : (20*p)%2 = 0 := by simp [Nat.mul_mod]
  have init := oddClean_drop_even (word p s h seed app) (20*p)
    (word_oddClean p s h seed app hp) heven
  exact oddClean_boundary (20*p) v heven (by omega) len
    (oddClean_run_of_c_alignment (20*p) _ _ _ n heven
      (word_oddClean p s h seed app hp) init run align)

#print axioms table_boundary_of_c_alignment
#print axioms marker_cleanup_boundary
#print axioms atomQueue_oddClean
#print axioms units_oddClean
#print axioms shifted_cleanup_boundary
#print axioms oddClean_run_of_c_alignment
#print axioms oddClean_append_even
#print axioms oddClean_append_b
#print axioms oddClean_drop_even
#print axioms oddClean_step
#print axioms oddClean_boundary
#print axioms odd_track_b
#print axioms word_oddClean
#print axioms boundary_in_old_input
#print axioms startup_boundary_before_completion
end NearyPCP4.Table1
