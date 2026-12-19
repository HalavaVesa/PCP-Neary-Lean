import NearyPCP4.ResidualSafety
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace NearyPCP4.Table1
open NearyPCP4

/-- One ordinary old atom with an arbitrary physical FIFO suffix. -/
theorem old_atom_step_suffix (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (m m' : Nat) (a : Atom) (out : List Atom) (waiting : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (st : AtomStep p s h app m [a] m' out) :
    ∃ n, 0 < n ∧ fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((atomWord (word p s h seed app) a).drop (phase p m) ++ waiting)
      ((waiting ++ atomQueue (word p s h seed app) out).drop (phase p m')) := by
  let u := word p s h seed app
  cases st with
  | neutral m =>
    have hr := neutral_suffix p s h m seed app waiting hp hm (by omega)
    exact ⟨s, by omega, by simpa [atomWord, atomQueue, List.flatMap_replicate, u] using hr⟩
  | epsilon m =>
    have hlen : (if m = 0 then .b :: paddingRow p s m else paddingRow p s m).length =
        s + (if m = 0 then 1 else 0) := by
      have hh := paddingRow_length p s m hp hs
      split <;> simp [hh]
    have hr := physical_block_suffix p s h m 8 seed app
      (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) waiting
      (atomQueue u (List.replicate p .epsilon ++ List.replicate
        (if m = 0 then s-21*p+1 else s-21*p) .neutral)) hp hm (by omega) (by omega) hlen
      (epsilon_block_samples p s h m seed app hp hm hs) (atom_emit_padding u p s m hp)
    exact ⟨s + (if m = 0 then 1 else 0), by split <;> omega, by simpa [atomWord, u] using hr⟩
  | zero m =>
    have hlen : (if m = 0 then .b :: paddingRow p s m else paddingRow p s m).length =
        s + (if m = 0 then 1 else 0) := by
      have hh := paddingRow_length p s m hp hs
      split <;> simp [hh]
    have hr := physical_block_suffix p s h m 12 seed app
      (if m = 0 then .b :: paddingRow p s m else paddingRow p s m) waiting
      (atomQueue u (List.replicate p .epsilon ++ List.replicate
        (if m = 0 then s-21*p+1 else s-21*p) .neutral)) hp hm (by omega) (by omega) hlen
      (zero_block_samples p s h m seed app hp hm hs) (atom_emit_padding u p s m hp)
    exact ⟨s + (if m = 0 then 1 else 0), by split <;> omega, by simpa [atomWord, u] using hr⟩
  | one m ne =>
    have hwrap : m = 0 → app m ≠ [] := by intro he; simpa [he] using hzero
    have hlen : (if m = 0 then .b :: oneRow s h m app else oneRow s h m app).length =
        s + (if m = 0 then 1 else 0) := by
      have hh := oneRow_length s h m app (by omega) (hbound m) (by intro hz _; exact hwrap hz)
      split <;> simp [hh]
    have hr := physical_block_suffix p s h m 16 seed app
      (if m = 0 then .b :: oneRow s h m app else oneRow s h m app) waiting
      (atomQueue u ((app m).map Atom.bit ++ List.replicate
        (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral))
      hp hm (by omega) (by omega) hlen
      (one_block_samples p s h m seed app hp hm (by omega) (hbound m) (by intro hz _; exact hwrap hz))
      (atom_emit_one u s h m app ne hwrap)
    exact ⟨s + (if m = 0 then 1 else 0), by split <;> omega, by simpa [atomWord, u] using hr⟩

inductive OldTraversal (p s h : Nat) (app : Nat → List Bool) : Nat → List Atom → Nat → List Atom → Prop where
  | nil (m) : OldTraversal p s h app m [] m []
  | cons {m q r : Nat} {a : Atom} {xs out more : List Atom}
      (st : AtomStep p s h app m [a] q out)
      (tail : OldTraversal p s h app q xs r more) :
      OldTraversal p s h app m (a :: xs) r (out ++ more)

/-- Physical traversal of the ordered old list, with arbitrary marker and
FIFO outputs behind it. The relation explicitly forbids exceptional atoms. -/
theorem old_traversal_physical (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    {m q : Nat} {old out : List Atom} (waiting : List Sym)
    (hp : 0 < p) (hm : m < p) (hs : 21*p ≤ s)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (run : OldTraversal p s h app m old q out) :
    ∃ n, fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((atomQueue (word p s h seed app) old ++ waiting).drop (phase p m))
      ((waiting ++ atomQueue (word p s h seed app) out).drop (phase p q)) := by
  induction run generalizing waiting with
  | nil m => exact ⟨0, by simpa [atomQueue] using (fifoRun.zero (β := 20*p)
      (prod := binaryProduction (word p s h seed app)) (waiting.drop (phase p m)))⟩
  | @cons m q r a xs out more st tail ih =>
    let u := word p s h seed app
    have ha : phase p m ≤ (atomWord u a).length :=
      Nat.le_of_lt (atom_length p s h m seed app a hp (by omega))
    obtain ⟨n, _, first⟩ := old_atom_step_suffix p s h seed app m q a out
      (atomQueue u xs ++ waiting) hp hm hs hbound hzero st
    have hq : q < p := atom_step_bounds p s h app m q [a] out hp hm st
    obtain ⟨k, last⟩ := ih (waiting ++ atomQueue u out) hq
    have last' : fifoRun (20*p) (binaryProduction u) k
        ((atomQueue u xs ++ waiting ++ atomQueue u out).drop (phase p q))
        ((waiting ++ atomQueue u out ++ atomQueue u more).drop (phase p r)) := by
      simpa [u, List.append_assoc] using last
    have both := fifoRun_append (20*p) (binaryProduction u) first last'
    refine ⟨n+k, ?_⟩
    simpa [u, atomQueue, List.flatMap_cons, List.flatMap_append, List.drop_append,
      Nat.sub_eq_zero_of_le ha, List.append_assoc] using both


def oldNext (p m : Nat) : Atom → Nat
  | .neutral => m
  | _ => (m+1)%p

def oldOutput (p s m : Nat) (app : Nat → List Bool) : Atom → List Atom
  | .neutral => List.replicate s .neutral
  | .epsilon | .bit false => List.replicate p .epsilon ++ List.replicate
      (if m = 0 then s-21*p+1 else s-21*p) .neutral
  | .bit true => (app m).map Atom.bit ++ List.replicate
      (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral

def oldSafe (p h : Nat) : Nat → List Atom → Prop
  | _, [] => True
  | m, a :: xs => (a = .bit true → m ≠ h) ∧ oldSafe p h (oldNext p m a) xs

/-- Exact old-only schedule from a local no-exception condition. It includes
partial epsilon groups and arbitrary trailing silent atoms. -/
theorem old_safe_traversal (p s h : Nat) (app : Nat → List Bool)
    (m : Nat) (old : List Atom) (safe : oldSafe p h m old) :
    ∃ q out, OldTraversal p s h app m old q out := by
  induction old generalizing m with
  | nil => exact ⟨m, [], OldTraversal.nil m⟩
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := safe
    obtain ⟨q, out, tail⟩ := ih (oldNext p m a) ht
    have st : AtomStep p s h app m [a] (oldNext p m a) (oldOutput p s m app a) := by
      cases a with
      | neutral => simpa [oldNext, oldOutput] using (AtomStep.neutral (p := p) (s := s) (h := h) (app := app) m [])
      | epsilon => simpa [oldNext, oldOutput] using (AtomStep.epsilon (p := p) (s := s) (h := h) (app := app) m [])
      | bit b =>
        cases b with
        | false => simpa [oldNext, oldOutput] using (AtomStep.zero (p := p) (s := s) (h := h) (app := app) m [])
        | true => simpa [oldNext, oldOutput] using (AtomStep.one (p := p) (s := s) (h := h) (app := app) m [] (ha rfl))
    exact ⟨q, _, OldTraversal.cons st tail⟩

/-- Any list of silent atoms is safe, regardless of packet boundaries. -/
theorem silent_atoms_old_safe (p h m : Nat) (old : List Atom)
    (hb : atomBits old = []) : oldSafe p h m old := by
  induction old generalizing m with
  | nil => trivial
  | cons a xs ih =>
    cases a with
    | neutral =>
      constructor
      · intro e; cases e
      · apply ih; simpa [atomBits] using hb
    | epsilon =>
      constructor
      · intro e; cases e
      · apply ih; simpa [atomBits] using hb
    | bit b => simp [atomBits] at hb


/-- Repeated silent epsilon atoms advance phase but never consult bit safety. -/
theorem old_safe_eps_prefix (p h m n : Nat) (xs : List Atom)
    (hp : 0 < p) (hm : m < p) (safe : oldSafe p h (advanceIndex p m n) xs) :
    oldSafe p h m (List.replicate n .epsilon ++ xs) := by
  induction n generalizing m with
  | zero => simpa [advanceIndex, Nat.mod_eq_of_lt hm] using safe
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, oldSafe]
    constructor
    · intro he; cases he
    · apply ih ((m+1)%p) (Nat.mod_lt _ hp)
      change oldSafe p h (advanceIndex p (nextIndex p m) n) xs
      rw [advanceIndex_succ]
      exact safe

/-- A complete padding packet restores the initial phase. -/
theorem old_safe_padding_prefix (p h m : Nat) (xs : List Atom)
    (hp : 0 < p) (hm : m < p) (safe : oldSafe p h m xs) :
    oldSafe p h m (List.replicate p .epsilon ++ xs) := by
  apply old_safe_eps_prefix p h m p xs hp hm
  simpa [advanceIndex, Nat.add_mod, Nat.mod_eq_of_lt hm] using safe

/-- Strict source safety for every replacement suffix transfers to every old
packet. `back` records the outputs already produced behind that suffix. -/
theorem packet_source_safety_to_old (p h : Nat) (app : Nat → List Bool)
    (hp : 0 < p) (qs : List Packet) : ∀ m (back : List Bool), m < p →
    (∀ replacement, SourceNoEarlier p h app (packetBits qs).length m
      (packetBits qs ++ replacement ++ back)) →
    oldSafe p h m (packetQueue p qs) := by
  induction qs with
  | nil => intro m back hm safe; trivial
  | cons a qs ih =>
    intro m back hm safe
    cases a with
    | silent q =>
      have ss : ∀ replacement, SourceNoEarlier p h app (packetBits qs).length m
          (packetBits qs ++ replacement ++ back) := by
        simpa [packetBits] using safe
      have rest := ih m back hm ss
      cases q with
      | neutral =>
        change oldSafe p h m (.neutral :: packetQueue p qs)
        constructor
        · intro he; cases he
        · exact rest
      | padding =>
        change oldSafe p h m (List.replicate p .epsilon ++ packetQueue p qs)
        exact old_safe_padding_prefix p h m _ hp hm rest
    | bit b =>
      have ord : b = true → m ≠ h := by
        intro hb eq
        have z := safe [] 0 (by simp [packetBits]) m
          (packetBits (.bit b :: qs) ++ [] ++ back) (SourceRun.zero _ _)
        apply z
        refine ⟨eq, packetBits qs ++ back, ?_⟩
        simp [packetBits, hb]
      have nxt : ∀ replacement, SourceNoEarlier p h app (packetBits qs).length ((m+1)%p)
          (packetBits qs ++ replacement ++ (back ++ (if b then app m else []))) := by
        intro replacement k hk q xs run
        have hlen : (packetBits (.bit b :: qs)).length = (packetBits qs).length + 1 := by
          change (b :: packetBits qs).length = _
          simp
        have no := safe replacement (k+1) (by rw [hlen]; omega) q xs
        apply no
        have run0 : SourceRun p app k ((m+1)%p)
            ((packetBits qs ++ replacement ++ back) ++ (if b then app m else [])) q xs := by
          simpa [List.append_assoc] using run
        have run' := SourceRun.cons b (packetBits qs ++ replacement ++ back) run0
        simpa [packetBits, List.append_assoc] using run'
      have rest := ih ((m+1)%p) (back ++ (if b then app m else [])) (Nat.mod_lt _ hp) nxt
      change oldSafe p h m (.bit b :: packetQueue p qs)
      exact ⟨by intro he; exact ord (by cases he; rfl), rest⟩

theorem old_traversal_bounds (p s h : Nat) (app : Nat → List Bool)
    (hp : 0 < p) {m q : Nat} {old out : List Atom}
    (run : OldTraversal p s h app m old q out) (hm : m < p) : q < p := by
  induction run with
  | nil => exact hm
  | cons st tail ih => exact ih (atom_step_bounds p s h app _ _ _ _ hp hm st)

/-- The firing-frontier construction leaves a complete packet queue after the
firing bit, including the silent material emitted by its prefix. -/
theorem packet_firing_frontier_ordered (p s h : Nat) (app : Nat → List Bool)
    (qs : List Packet) (tail : List Bool) (hp : 0 < p) (hh : h < p)
    (hb : packetBits qs = true :: tail) :
    ∃ n rest, AtomRun p s h app n h (packetQueue p qs) h
      (.bit true :: packetQueue p rest) ∧ packetBits rest = tail := by
  obtain ⟨silent, rest, _, hbits, hqueue⟩ := packet_split_first p qs true tail hb
  obtain ⟨n, out, hr⟩ := silent_prefix_progress p s h h app silent
    (.bit true :: packetQueue p rest) hp hh
  refine ⟨n, rest ++ out.map Packet.silent, ?_, ?_⟩
  · simpa [hqueue, packetQueue_append, packet_silent_expand] using hr
  · have hs : packetBits (out.map Packet.silent) = [] := by simp [packetBits, List.flatMap_map]
    simp [packetBits_append, hbits, hs]

/-- Exact physical first firing with its ordered packet residual, not merely
its bit projection. -/
theorem startup_firing_ordered_packets (p s h n : Nat) (seed tail : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : h < p) (hs : 21*p ≤ s)
    (hseed : seed ≠ []) (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (r : CyclicQuietRun p h app n 0 seed h (true :: tail)) :
    ∃ qs steps, packetBits qs = tail ∧
      fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
        ((word p s h seed app).drop (20*p))
        ((atomQueue (word p s h seed app) (.bit true :: packetQueue p qs)).drop (phase p h)) := by
  obtain ⟨k, qs, hr, hb⟩ := cyclic_quiet_packet_run p s h 0 h n app seed (true :: tail)
    (startupPackets s p seed) hp (by omega) (startupPackets_bits p s seed) r
  obtain ⟨j, rest, ht, hbits⟩ := packet_firing_frontier_ordered p s h app qs tail hp hh hb
  have hall : AtomRun p s h app (k+j) 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral)
      h (.bit true :: packetQueue p rest) := by
    simpa [startupPackets_expand] using atomRun_append p s h app hr ht
  obtain ⟨steps, hf⟩ := startup_to_firing_frontier p s h seed app (k+j) (packetQueue p rest)
    hp hs hseed hsize hbound hzero hall
  exact ⟨rest, steps, hbits, hf⟩

/-- The ordered, marker-aware physical traversal from a first source firing.
The strict source condition is only used on old bits, never beyond their end. -/
theorem source_firing_traverses_old (p s h t : Nat) (seed r : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : 0 < h) (hhp : h < p)
    (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (first : CyclicQuietRun p h app t 0 seed h (true :: r))
    (safe : ∀ replacement, SourceNoEarlier p h app r.length ((h+1)%p) (r ++ replacement)) :
    ∃ steps q out,
      fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
        ((word p s h seed app).drop (20*p))
        ((([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten) ++
          atomQueue (word p s h seed app) out).drop (phase p q)) ∧ q < p := by
  obtain ⟨qs, steps, hbits, front⟩ := startup_firing_ordered_packets p s h t seed r app
    hp hhp hs hseed hsize hbound hzero first
  let u := word p s h seed app
  let marker := [Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten
  have hl := Nat.le_of_lt (atom_length p s h h seed app (.bit true) hp (by omega))
  have hl' : phase p h ≤ (nearyBlock u 16).length := by simpa [atomWord, u] using hl
  have hc : (atomQueue u (.bit true :: packetQueue p qs)).drop (phase p h) =
      (nearyBlock u 16).drop (phase p h) ++ atomQueue u (packetQueue p qs) := by
    simp [atomQueue, atomWord, List.drop_append, Nat.sub_eq_zero_of_le hl']
  rw [hc] at front
  have fire := exceptional_block_traversal p s h seed app (atomQueue u (packetQueue p qs))
    hp hh hhp hs (hbound h)
  have hsaf : oldSafe p h ((h+1)%p) (packetQueue p qs) := by
    apply packet_source_safety_to_old p h app hp qs ((h+1)%p) [] (Nat.mod_lt _ hp)
    intro replacement
    simpa [hbits] using safe replacement
  obtain ⟨q, out, old⟩ := old_safe_traversal p s h app ((h+1)%p) (packetQueue p qs) hsaf
  obtain ⟨j, phys⟩ := old_traversal_physical p s h seed app marker hp (Nat.mod_lt _ hp)
    hs hbound hzero old
  have fire' : fifoRun (20*p) (binaryProduction u) s
      ((nearyBlock u 16).drop (phase p h) ++ atomQueue u (packetQueue p qs))
      ((atomQueue u (packetQueue p qs) ++ marker).drop (phase p ((h+1)%p))) := by
    simpa [u, marker] using fire
  have bound : q < p := old_traversal_bounds p s h app hp old (Nat.mod_lt _ hp)
  exact ⟨steps+s+j, q, out, fifoRun_append _ _ (fifoRun_append _ _ front fire') phys, bound⟩

/-- All phase cuts are 0 modulo four, including phase zero. -/
theorem phase_mod_four (p m : Nat) (hp : 0 < p) (hm : m < p) :
    phase p m % 4 = 0 := by
  by_cases he : m = 0
  · subst m; simp [phase_zero p hp]
  · rw [phase_positive p m (by omega) hm]; omega

/-- Even if the crossing skips both b's, the exact cut into U is 2 mod 4. -/
theorem marker_swallowed_offset (p m : Nat) (hp : 0 < p) (hm : m < p) :
    2 ≤ phase p m ∧ (phase p m - 2) % 4 = 2 := by
  have hh := phase_mod_four p m hp hm
  have hlo : 4 ≤ phase p m := by
    by_cases he : m = 0
    · subst m; simp [phase_zero p hp]
    · rw [phase_positive p m (by omega) hm]; omega
  omega

theorem marker_cut_exact (p m : Nat) (u : List Sym) (hp : 0 < p) (hm : m < p) :
    ([Sym.b, Sym.b] ++ u).drop (phase p m) = u.drop (phase p m - 2) ∧
      (phase p m - 2) % 4 = 2 := by
  have hh := marker_swallowed_offset p m hp hm
  constructor
  · simpa using (empty_old_marker_swallowed u 3 (phase p m) hh.1)
  · exact hh.2

/-- A segment is clean on local 2-mod-4 positions. -/
def ShiftClean (xs : List Sym) : Prop :=
  ∀ i, i < xs.length → i % 4 = 2 → xs[i]? = some .b

theorem shiftClean_append (xs ys : List Sym) (hx : ShiftClean xs) (hy : ShiftClean ys)
    (hlen : xs.length % 4 = 0) : ShiftClean (xs ++ ys) := by
  intro i hi hm
  by_cases h : i < xs.length
  · rw [List.getElem?_append_left h]
    exact hx i h hm
  · have he : xs.length ≤ i := by omega
    rw [List.getElem?_append_right he]
    apply hy (i-xs.length) (by simp only [List.length_append] at hi; omega)
    omega

theorem shiftClean_replicate_b (n : Nat) : ShiftClean (List.replicate n .b) := by
  intro i hi hm
  have hi' : i < n := by simpa using hi
  simp [hi']

/-- All 2-mod-4 positions of the actual interleaved table are b. -/
theorem word_shiftClean (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) : ShiftClean (word p s h seed app) := by
  intro i hi hm
  let β := 20*p
  have hb : 0 < β := by dsimp [β]; omega
  have hi' : i < s*β := by simpa [word_length, β] using hi
  have hβ4 : 4 ∣ β := by dsimp [β]; exact ⟨5*p, by omega⟩
  have hm' : (i%β)%4 = 2 := by rw [Nat.mod_mod_of_dvd i hβ4]; exact hm
  have hj : i/β < s := (Nat.div_lt_iff_lt_mul hb).2 hi'
  have pos : (i/β)*β+i%β = i := by
    simpa [Nat.mul_comm] using Nat.div_add_mod i β
  rw [← pos]
  exact shifted_track_b p s h (i%β) (i/β) seed app hp (Nat.mod_lt _ hb) hm' hj

theorem atom_word_shiftClean (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (a : Atom) : ShiftClean (atomWord (word p s h seed app) a) := by
  have hw := word_shiftClean p s h seed app hp
  have hu : (word p s h seed app).length % 4 = 0 := by
    rw [word_length, Nat.mul_mod]
    simp [Nat.mul_mod]
  have block (a : Nat) (ha : a % 4 = 0) : ShiftClean (nearyBlock (word p s h seed app) a) := by
    unfold nearyBlock
    rw [List.append_assoc]
    apply shiftClean_append _ _ (shiftClean_replicate_b a) ?_ (by simpa using ha)
    exact shiftClean_append _ _ hw (shiftClean_replicate_b _) hu
  cases a with
  | neutral => exact hw
  | epsilon => exact block 8 (by decide)
  | bit b => cases b <;> exact block _ (by decide)

theorem atom_word_length_mod_four (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (a : Atom) : (atomWord (word p s h seed app) a).length % 4 = 0 := by
  have hu : (word p s h seed app).length % 4 = 0 := by
    rw [word_length, Nat.mul_mod]
    simp [Nat.mul_mod]
  cases a with
  | neutral => exact hu
  | epsilon =>
    change (nearyBlock (word p s h seed app) 8).length % 4 = 0
    rw [nearyBlock_length _ _ (by omega), Nat.add_mod, hu]
  | bit b =>
    change (nearyBlock (word p s h seed app) (if b then 16 else 12)).length % 4 = 0
    rw [nearyBlock_length _ _ (by cases b <;> decide), Nat.add_mod, hu]

theorem atomQueue_shiftClean (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (xs : List Atom) : ShiftClean (atomQueue (word p s h seed app) xs) := by
  induction xs with
  | nil => intro i hi; simp [atomQueue] at hi
  | cons a xs ih =>
    change ShiftClean (atomWord (word p s h seed app) a ++ atomQueue (word p s h seed app) xs)
    exact shiftClean_append _ _ (atom_word_shiftClean p s h seed app hp a) ih
      (atom_word_length_mod_four p s h seed app a)

theorem units_shiftClean (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (n : Nat) (out : List Atom) :
    ShiftClean ((List.replicate n (word p s h seed app)).flatten ++
      atomQueue (word p s h seed app) out) := by
  induction n with
  | zero => simpa using atomQueue_shiftClean p s h seed app hp out
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    exact shiftClean_append _ _ (word_shiftClean p s h seed app hp) ih (by rw [word_length, Nat.mul_mod]; simp [Nat.mul_mod])

/-- Exact shifted reads after the marker is consumed in the final crossing. -/
theorem marker_endpoint_samples_b (p s h q : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hq : q < p) (out : List Atom) :
    let u := word p s h seed app
    let w := (([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten) ++ atomQueue u out).drop (phase p q)
    ∀ k, k*(20*p) < w.length → w[k*(20*p)]? = some .b := by
  dsimp only
  let u := word p s h seed app
  let v := (List.replicate (s-2) u).flatten ++ atomQueue u out
  have cut := marker_cut_exact p q v hp hq
  have he : (([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten) ++ atomQueue u out).drop (phase p q) =
      v.drop (phase p q-2) := by simpa [v, List.append_assoc] using cut.1
  rw [he]
  intro k hk
  have hc := units_shiftClean p s h seed app hp (s-2) out
  change ShiftClean v at hc
  rw [List.getElem?_drop]
  apply hc (phase p q-2+k*(20*p))
  · simp only [List.length_drop] at hk; omega
  · rw [Nat.add_mod, Nat.mul_mod]
    simp [Nat.mul_mod, cut.2]

/-- If all sampled positions of a sufficiently long finite queue are b,
self-funded FIFO crossing yields an all-b queue. No alignment is assumed. -/
theorem sampled_queue_to_all_b (β n : Nat) (u xs : List Sym)
    (hβ : 0 < β) (hlo : n*β < xs.length) (hhi : xs.length ≤ (n+1)*β)
    (hcount : β-1 ≤ n) (hu : 1 ≤ u.length)
    (samples : ∀ k, k < n+1 → xs[k*β]? = some Sym.b) :
    fifoRun β (binaryProduction u) (n+1) xs
      (List.replicate ((n+1)-((n+1)*β-xs.length)) .b) := by
  have hprod : ∀ a, 1 ≤ (binaryProduction u a).length := by
    intro a; cases a <;> simp [binaryProduction, hu]
  have hr := sampled_self_funded β n ((n+1)*β-xs.length) (binaryProduction u)
    xs (List.replicate (n+1) Sym.b) hβ hlo hhi (by omega) hcount hprod
    (by simp) (by intro k hk; simpa [List.getElem?_replicate, hk] using samples k hk)
  simpa [binaryProduction, List.flatMap_replicate, List.drop_replicate] using hr

/-- Shift cleanliness is preserved by one legal b-read: the remaining
original segment stays on the same grid, and the appended b is harmless. -/
theorem shifted_sample_b_step (β : Nat) (u w : List Sym)
    (hβ : 0 < β) (hmod : β % 4 = 0) (len : β ≤ w.length)
    (clean : ∀ k, k*β < w.length → w[k*β]? = some .b) :
    ∃ v, fifoStep β (binaryProduction u) w v ∧ v.length = w.length-(β-1) ∧
      (∀ k, k*β < v.length → v[k*β]? = some .b) := by
  have head := clean 0 (by simp; omega)
  cases w with
  | nil => simp at len; omega
  | cons a ws =>
    have ea : a = Sym.b := by simpa using head
    subst a
    let v := (Sym.b :: ws).drop β ++ [Sym.b]
    have st : fifoStep β (binaryProduction u) (Sym.b :: ws) v :=
      ⟨.b, ws, rfl, len, rfl⟩
    refine ⟨v, st, ?_, ?_⟩
    · simp only [v, List.length_append, List.length_drop, List.length_cons, List.length_nil]
      have ln : β ≤ ws.length + 1 := by simpa using len
      omega
    · intro k hk
      by_cases h : k*β < ((Sym.b :: ws).drop β).length
      · rw [show v = (Sym.b :: ws).drop β ++ [Sym.b] from rfl,
          List.getElem?_append_left h, List.getElem?_drop]
        have he : β + k*β = (k+1)*β := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [he]
        apply clean (k+1)
        simp only [List.length_drop] at h
        omega
      · have he : k*β = ((Sym.b :: ws).drop β).length := by
          simp only [v, List.length_append, List.length_cons, List.length_nil] at hk
          omega
        simp [v, he]

/-- A queue whose deletion-grid samples are all b reaches a short queue;
this covers the short-before-one-full-traversal case. -/
theorem shifted_samples_terminate (β : Nat) (u w : List Sym)
    (hβ : 2 ≤ β) (hmod : β % 4 = 0)
    (clean : ∀ k, k*β < w.length → w[k*β]? = some .b) :
    ∃ n v, fifoRun β (binaryProduction u) n w v ∧ v.length < β := by
  have general : ∀ N, ∀ w : List Sym, w.length = N →
      (∀ k, k*β < w.length → w[k*β]? = some .b) →
      ∃ n v, fifoRun β (binaryProduction u) n w v ∧ v.length < β := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro w hw hc
      by_cases short : w.length < β
      · exact ⟨0, w, fifoRun.zero _, short⟩
      · obtain ⟨v, st, hl, hv⟩ := shifted_sample_b_step β u w (by omega) hmod (by omega) hc
        have less : v.length < N := by omega
        obtain ⟨n, z, run, short⟩ := ih v.length less v rfl hv
        exact ⟨n+1, z, fifoRun.cons st run, short⟩
  exact general w.length w rfl clean

/-- In a reachable shifted-grid queue, any short terminal queue has exactly
β-1 symbols. Its last remaining symbols are b after one complete traversal;
this theorem needs only shortness and not that stronger assertion. -/
theorem reachable_shifted_terminates_exact_length (p s h q : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hs : 2 ≤ s)
    (hsize : (20*p-1) ∣ s-1) (hq : q < p) (out : List Atom)
    (steps : Nat)
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
      ((word p s h seed app).drop (20*p))
      ((([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten) ++
        atomQueue (word p s h seed app) out).drop (phase p q))) :
    ∃ n v, fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) v ∧ v.length = 20*p-1 := by
  let u := word p s h seed app
  let w := (([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten) ++ atomQueue u out).drop (phase p q)
  obtain ⟨j, v, post, short⟩ := shifted_samples_terminate (20*p) u w (by omega)
    (by simp [Nat.mul_mod]) (marker_endpoint_samples_b p s h q seed app hp hq out)
  have all := fifoRun_append _ _ run post
  have div := raw_length_multiple p s h seed app hp (by omega) hsize all
  have hinit : u.drop (20*p) ≠ [] := by
    have hl : 0 < (u.drop (20*p)).length := by
      simp only [List.length_drop, u, word_length]
      have hh := Nat.mul_le_mul_right (20*p) hs
      omega
    intro e; simp [e] at hl
  have un : u ≠ [] := by
    intro e
    have hl := word_length p s h seed app
    change u.length = s*(20*p) at hl
    rw [e] at hl
    simp only [List.length_nil] at hl
    have hh := Nat.mul_le_mul_right (20*p) hs
    omega
  have nv := fifo_run_nonempty (20*p) u un hinit all
  have pos : 0 < v.length := List.length_pos_iff.mpr nv
  have he : v.length = 20*p-1 := positive_short_multiple (20*p) v.length (by omega) pos short div
  exact ⟨steps+j, v, all, he⟩

/-- FIFO output from any run consists of the surviving original suffix followed
by productions; its number of removed old symbols is exactly n*β. -/
theorem fifo_run_suffix (β : Nat) (u : List Sym) {n : Nat} {w v : List Sym}
    (run : fifoRun β (binaryProduction u) n w v) :
    ∃ out, v = w.drop (n*β) ++ out := by
  induction run with
  | zero => exact ⟨[], by simp⟩
  | @cons n w mid v st tail ih =>
    obtain ⟨a, rest, eq, len, next⟩ := st
    obtain ⟨out, hv⟩ := ih
    subst w
    rw [next] at hv
    refine ⟨((binaryProduction u a).drop (n*β - ((a :: rest).drop β).length)) ++ out, ?_⟩
    rw [hv, List.drop_append, List.drop_drop]
    simp only [Nat.add_mul, Nat.one_mul]
    simp [Nat.add_comm, List.append_assoc]

/-- Every read in a shifted-grid computation is b. The `out` list contains
only b even if the run ends before its old input is exhausted. -/
theorem shifted_run_suffix (β : Nat) (u : List Sym) {n : Nat} {w v : List Sym}
    (hβ : 0 < β) (hmod : β % 4 = 0) (run : fifoRun β (binaryProduction u) n w v)
    (clean : ∀ k, k*β < w.length → w[k*β]? = some .b) :
    ∃ out, v = w.drop (n*β) ++ out ∧ ∀ a ∈ out, a = Sym.b := by
  induction run with
  | zero => exact ⟨[], by simp, by simp⟩
  | @cons n w mid v st tail ih =>
    obtain ⟨a, rest, eq, len, next⟩ := st
    have head := clean 0 (by simp; omega)
    rw [eq] at head
    have ea : a = Sym.b := by simpa using head
    subst a
    have len' : β ≤ (Sym.b :: rest).length := by simpa [eq] using len
    let mid' := (Sym.b :: rest).drop β ++ [Sym.b]
    have midEq : mid = mid' := by simpa [mid', binaryProduction, eq] using next
    have st' : fifoStep β (binaryProduction u) w mid := by
      exact ⟨.b, rest, eq, len, next⟩
    obtain ⟨z, stz, _, cleanz⟩ := shifted_sample_b_step β u w hβ hmod len clean
    have ez : z = mid := fifoStep_deterministic β _ stz st'
    subst z
    obtain ⟨out, hv, hout⟩ := ih cleanz
    rw [midEq] at hv
    refine ⟨([Sym.b].drop (n*β - ((Sym.b :: rest).drop β).length)) ++ out, ?_, ?_⟩
    · rw [hv, List.drop_append, List.drop_drop, eq]
      simp only [Nat.add_mul, Nat.one_mul]
      simp [Nat.add_comm, List.append_assoc]
    · intro a ha
      simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · have sub := List.mem_of_mem_drop ha
        simpa using sub
      · exact hout a ha

/-- On a b-only grid, execution either becomes short or consumes every
original symbol and thereby reaches an all-b queue. -/
theorem shifted_reaches_all_b_or_short (β : Nat) (u w : List Sym)
    (hβ : 2 ≤ β) (hmod : β % 4 = 0)
    (clean : ∀ k, k*β < w.length → w[k*β]? = some .b) :
    ∃ n v, fifoRun β (binaryProduction u) n w v ∧
      (v.length < β ∨ ∃ size, v = List.replicate size .b) := by
  let limit := w.length/β + 1
  have loop : ∀ fuel n v, n+fuel = limit →
      fifoRun β (binaryProduction u) n w v →
      (∀ k, k*β < v.length → v[k*β]? = some .b) →
      ∃ j z, fifoRun β (binaryProduction u) j w z ∧
        (z.length < β ∨ ∃ size, z = List.replicate size .b) := by
    intro fuel
    induction fuel with
    | zero =>
      intro n v hn run cv
      have exhausted : w.length ≤ n*β := by
        have ht := Nat.mod_lt w.length (by omega : 0 < β)
        have hd := Nat.div_add_mod w.length β
        rw [Nat.mul_comm β] at hd
        dsimp [limit] at hn
        rw [show n = w.length/β+1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      obtain ⟨added, eq, hb⟩ := shifted_run_suffix β u (by omega) hmod run clean
      have e : v = added := by rw [eq, List.drop_eq_nil_of_le exhausted]; simp
      exact ⟨n, v, run, Or.inr ⟨v.length, by rw [e]; exact List.eq_replicate_of_mem hb⟩⟩
    | succ fuel ih =>
      intro n v hn run cv
      by_cases short : v.length < β
      · exact ⟨n, v, run, Or.inl short⟩
      · obtain ⟨next, st, _, cn⟩ := shifted_sample_b_step β u v (by omega) hmod (by omega) cv
        have one := fifoRun.cons st (fifoRun.zero next)
        have joined := fifoRun_append β _ run one
        exact ih (n+1) next (by omega) (by simpa using joined) cn

  exact loop limit 0 w (by simp) (fifoRun.zero _) clean

/-- If the shifted queue reaches an all-b word, drain exactly; alternatively
it may halt short before traversing all old symbols. -/
theorem reachable_shifted_cleanup (p s h q : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hs : 2 ≤ s)
    (hsize : (20*p-1) ∣ s-1) (hq : q < p) (out : List Atom)
    (steps : Nat)
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
      ((word p s h seed app).drop (20*p))
      ((([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten) ++
        atomQueue (word p s h seed app) out).drop (phase p q))) :
    ∃ n v, fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) v ∧ v.length = 20*p-1 ∧
      (v = List.replicate (20*p-1) .b ∨ v.length < 20*p) := by
  let u := word p s h seed app
  let w := (([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten) ++ atomQueue u out).drop (phase p q)
  obtain ⟨j, v, post, alt⟩ := shifted_reaches_all_b_or_short (20*p) u w (by omega)
    (by simp [Nat.mul_mod]) (marker_endpoint_samples_b p s h q seed app hp hq out)
  have all := fifoRun_append _ _ run post
  rcases alt with short | ⟨size, rfl⟩
  · have div := raw_length_multiple p s h seed app hp (by omega) hsize all
    have hinit : u.drop (20*p) ≠ [] := by
      have hl : 0 < (u.drop (20*p)).length := by
        simp only [List.length_drop, u, word_length]
        have hh := Nat.mul_le_mul_right (20*p) hs
        omega
      intro e; simp [e] at hl
    have un : u ≠ [] := by
      intro e
      have hl := word_length p s h seed app
      change u.length = s*(20*p) at hl
      rw [e] at hl
      simp only [List.length_nil] at hl
      have hh := Nat.mul_le_mul_right (20*p) hs
      omega
    have nv := fifo_run_nonempty (20*p) u un hinit all
    have pos : 0 < v.length := List.length_pos_iff.mpr nv
    have he := positive_short_multiple (20*p) v.length (by omega) pos short div
    exact ⟨steps+j, v, all, he, Or.inr short⟩
  · obtain ⟨k, drain⟩ := reachable_all_b_drains_exact p s h seed app hp hs hsize size (steps+j) all
    exact ⟨steps+j+k, _, fifoRun_append _ _ all drain, by simp, Or.inl rfl⟩

/-- First source firing implies physical termination under the strict residual
safety theorem. -/
theorem source_firing_implies_raw_halt (p s h t : Nat) (seed r : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : 0 < h) (hhp : h < p)
    (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (first : CyclicQuietRun p h app t 0 seed h (true :: r))
    (safe : ∀ replacement, SourceNoEarlier p h app r.length ((h+1)%p) (r ++ replacement)) :
    ∃ n v, fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) v ∧ v.length < 20*p := by
  obtain ⟨steps, q, out, run, hq⟩ := source_firing_traverses_old p s h t seed r app
    hp hh hhp hs hseed hsize hbound hzero first safe
  let u := word p s h seed app
  let w := (([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten) ++ atomQueue u out).drop (phase p q)
  obtain ⟨j, v, post, short⟩ := shifted_samples_terminate (20*p) u w (by omega)
    (by simp [Nat.mul_mod]) (marker_endpoint_samples_b p s h q seed app hp hq out)
  exact ⟨steps+j, v, fifoRun_append _ _ run post, short⟩

/-- The corrected marker contributes at least s−2 complete copies of U. -/
theorem marker_endpoint_length_lower (p s h q : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (_hq : q < p) (hs : 3 ≤ s) (out : List Atom) :
    (s-3)*(20*p) ≤
      ((([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten) ++
        atomQueue (word p s h seed app) out).drop (phase p q)).length := by
  have hlrep : ∀ n : Nat, ((List.replicate n (word p s h seed app)).flatten).length = n*(s*(20*p)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append, word_length, ih]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have phase : phase p q < 20*p := Nat.mod_lt _ (by omega)
  simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil, hlrep]
  have bound : 20*p ≤ (s-2)*(s*(20*p)) := by
    have h1 : 1 ≤ s-2 := by omega
    have h2 : 1 ≤ s := by omega
    have a := Nat.mul_le_mul_right (20*p) h2
    have b := Nat.mul_le_mul_right (s*(20*p)) h1
    omega
  have comparison : (s-3)*(20*p) + 20*p ≤ (s-2)*(s*(20*p)) := by
    have he : (s-3)*(20*p)+20*p = (s-2)*(20*p) := by
      calc
        (s-3)*(20*p)+20*p = ((s-3)+1)*(20*p) := by rw [Nat.add_mul, Nat.one_mul]
        _ = (s-2)*(20*p) := by congr 1 <;> omega
    rw [he]
    have a := Nat.mul_le_mul_left (20*p) (show s-2 ≤ (s-2)*s by
      have hm := Nat.mul_le_mul_left (s-2) (show 1 ≤ s by omega)
      simpa using hm)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using a
  omega

/-- A long b-sampled queue cannot become short before all old symbols have
been traversed. -/
theorem shifted_large_reaches_all_b (β : Nat) (u w : List Sym)
    (hβ : 2 ≤ β) (hmod : β % 4 = 0) (large : β*(β-1) ≤ w.length)
    (clean : ∀ k, k*β < w.length → w[k*β]? = some .b) :
    ∃ n size, fifoRun β (binaryProduction u) n w (List.replicate size .b) := by
  let limit := w.length/β + 1
  have loop : ∀ fuel n v, n+fuel = limit →
      fifoRun β (binaryProduction u) n w v →
      v.length + n*(β-1) = w.length →
      (∀ k, k*β < v.length → v[k*β]? = some .b) →
      ∃ j size, fifoRun β (binaryProduction u) j w (List.replicate size .b) := by
    intro fuel
    induction fuel with
    | zero =>
      intro n v hn run hl cv
      have exhausted : w.length ≤ n*β := by
        have ht := Nat.mod_lt w.length (by omega : 0 < β)
        have hd := Nat.div_add_mod w.length β
        rw [Nat.mul_comm β] at hd
        dsimp [limit] at hn
        rw [show n = w.length/β+1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      obtain ⟨added, eq, hb⟩ := shifted_run_suffix β u (by omega) hmod run clean
      have e : v = added := by rw [eq, List.drop_eq_nil_of_le exhausted]; simp
      rw [e] at run
      have ee := List.eq_replicate_of_mem hb
      exact ⟨n, added.length, by rw [← ee]; exact run⟩
    | succ fuel ih =>
      intro n v hn run hl cv
      by_cases exhausted : w.length ≤ n*β
      · obtain ⟨added, eq, hb⟩ := shifted_run_suffix β u (by omega) hmod run clean
        have e : v = added := by rw [eq, List.drop_eq_nil_of_le exhausted]; simp
        rw [e] at run
        have ee := List.eq_replicate_of_mem hb
        exact ⟨n, added.length, by rw [← ee]; exact run⟩
      · have live : β ≤ v.length := by
          have below : n*β < w.length := by omega
          by_cases nsmall : n < β-1
          · have hprod : n*(β-1) ≤ (β-2)*(β-1) :=
              Nat.mul_le_mul_right (β-1) (by omega)
            have he : (β-2)*(β-1) + β ≤ β*(β-1) := by
              have hid : β*(β-1) = (β-2)*(β-1) + 2*(β-1) := by
                rw [← Nat.add_mul]
                congr 1
                omega
              omega
            omega
          · have hm : (β-1)*(β-1) ≤ n*(β-1) := Nat.mul_le_mul_right _ (by omega)
            -- Since old input remains, its positive suffix together with the
            -- previously produced b's keeps the queue at least β long.
            obtain ⟨added, eq, hb⟩ := shifted_run_suffix β u (by omega) hmod run clean
            have oldpos : 0 < (w.drop (n*β)).length := by simp; omega
            -- The exact length equation rules out the short configuration.
            have diff : n*(β-1) + β ≤ w.length := by
              have he : n*(β-1)+β ≤ n*β+1 := by
                have hid : n*(β-1)+n = n*β := by
                  calc
                    n*(β-1)+n = n*((β-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
                    _ = n*β := by rw [Nat.sub_add_cancel (by omega : 1 ≤ β)]
                omega
              omega
            omega
        obtain ⟨next, st, dec, cn⟩ := shifted_sample_b_step β u v (by omega) hmod live cv
        have one := fifoRun.cons st (fifoRun.zero next)
        have joined := fifoRun_append β _ run one
        have nextlen : next.length + (n+1)*(β-1) = w.length := by
          rw [dec, Nat.add_mul, Nat.one_mul]
          omega
        exact ih (n+1) next (by omega) (by simpa using joined) nextlen cn
  exact loop limit 0 w (by simp) (fifoRun.zero _) (by simp) clean

/-- The actual corrected marker has enough U copies for a complete all-b
traversal under the construction's existing size bound. -/
theorem reachable_marker_all_b (p s h q : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hs : 21*p ≤ s) (hh : 0 < h) (hhp : h < p) (hq : q < p)
    (out : List Atom) (steps : Nat)
    (run : fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
      ((word p s h seed app).drop (20*p))
      ((([Sym.b,Sym.b] ++ (List.replicate (s-2) (word p s h seed app)).flatten) ++
        atomQueue (word p s h seed app) out).drop (phase p q))) :
    ∃ n size, fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) (List.replicate size .b) := by
  let u := word p s h seed app
  let w := (([Sym.b,Sym.b] ++ (List.replicate (s-2) u).flatten) ++ atomQueue u out).drop (phase p q)
  have low := marker_endpoint_length_lower p s h q seed app hp hq (by omega) out
  have large : (20*p)*(20*p-1) ≤ w.length := by
    have hmul := Nat.mul_le_mul_right (20*p) (show 20*p-1 ≤ s-3 by omega)
    have hh : (s-3)*(20*p) ≤ w.length := by exact low
    have ht := Nat.le_trans hmul hh
    simpa only [Nat.mul_comm] using ht
  obtain ⟨j, size, post⟩ := shifted_large_reaches_all_b (20*p) u w (by omega)
    (by simp [Nat.mul_mod]) large (marker_endpoint_samples_b p s h q seed app hp hq out)
  exact ⟨steps+j, size, fifoRun_append _ _ run post⟩

/-- Strict first-firing safety yields the exact all-b terminal word under
Neary's congruent padding choice, using the existing bounds unchanged. -/
theorem source_firing_drains_exact (p s h t : Nat) (seed r : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : 0 < h) (hhp : h < p)
    (hs : 21*p ≤ s) (hseed : seed ≠ [])
    (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (hcong : (20*p-1) ∣ s-1)
    (first : CyclicQuietRun p h app t 0 seed h (true :: r))
    (safe : ∀ replacement, SourceNoEarlier p h app r.length ((h+1)%p) (r ++ replacement)) :
    ∃ n, fifoRun (20*p) (binaryProduction (word p s h seed app)) n
      ((word p s h seed app).drop (20*p)) (List.replicate (20*p-1) .b) := by
  obtain ⟨steps, q, out, run, hq⟩ := source_firing_traverses_old p s h t seed r app
    hp hh hhp hs hseed hsize hbound hzero first safe
  obtain ⟨j, size, allb⟩ := reachable_marker_all_b p s h q seed app hp hs hh hhp hq out steps run
  obtain ⟨k, drain⟩ := reachable_all_b_drains_exact p s h seed app hp (by omega) hcong size j allb
  exact ⟨j+k, fifoRun_append _ _ allb drain⟩

#print axioms source_firing_drains_exact
#print axioms reachable_marker_all_b
#print axioms shifted_large_reaches_all_b
#print axioms marker_endpoint_length_lower
#print axioms source_firing_implies_raw_halt
#print axioms reachable_shifted_cleanup
#print axioms shifted_reaches_all_b_or_short
#print axioms shifted_run_suffix
#print axioms fifo_run_suffix
#print axioms reachable_shifted_terminates_exact_length
#print axioms shifted_samples_terminate
#print axioms shifted_sample_b_step
#print axioms marker_endpoint_samples_b
#print axioms atomQueue_shiftClean
#print axioms word_shiftClean
#print axioms source_firing_traverses_old
#print axioms startup_firing_ordered_packets
#print axioms packet_firing_frontier_ordered
#print axioms packet_source_safety_to_old
#print axioms old_safe_padding_prefix
#print axioms old_safe_traversal
#print axioms silent_atoms_old_safe
#print axioms phase_mod_four
#print axioms marker_swallowed_offset
#print axioms marker_cut_exact
#print axioms sampled_queue_to_all_b
#print axioms old_atom_step_suffix
#print axioms old_traversal_physical
end NearyPCP4.Table1
