import NearyPCP4.Table1

namespace NearyPCP4.Table1

def nextIndex (p m : Nat) : Nat := (m+1)%p

def paddingAtoms (p s m : Nat) : List Atom :=
  List.replicate p .epsilon ++ List.replicate (if m = 0 then s-21*p+1 else s-21*p) .neutral

def epsilonOutputs (p s m : Nat) : Nat → List Atom
  | 0 => []
  | n+1 => paddingAtoms p s m ++ epsilonOutputs p s (nextIndex p m) n

def advanceIndex (p m n : Nat) : Nat := (m+n)%p

theorem advanceIndex_succ (p m n : Nat) :
    advanceIndex p (nextIndex p m) n = advanceIndex p m (n+1) := by
  unfold advanceIndex nextIndex
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- Traverse a contiguous run of epsilons, without consuming any output ahead
of the old suffix. The emitted packets are recorded in FIFO order. -/
theorem epsilon_run (p s h m n : Nat) (app : Nat → List Bool) (rest : List Atom)
    (hp : 0 < p) (hm : m < p) :
    AtomRun p s h app n m (List.replicate n .epsilon ++ rest)
      (advanceIndex p m n) (rest ++ epsilonOutputs p s m n) := by
  induction n generalizing m rest with
  | zero => simpa [advanceIndex, Nat.mod_eq_of_lt hm, epsilonOutputs] using
      (AtomRun.zero (p := p) (s := s) (h := h) (app := app) m rest)
  | succ n ih =>
    have hr := ih (nextIndex p m) (rest ++ paddingAtoms p s m) (Nat.mod_lt _ hp)
    have hr' : AtomRun p s h app n ((m+1)%p)
        ((List.replicate n .epsilon ++ rest) ++ paddingAtoms p s m)
        (advanceIndex p (nextIndex p m) n)
        ((rest ++ paddingAtoms p s m) ++ epsilonOutputs p s (nextIndex p m) n) := by
      simpa [nextIndex, List.append_assoc] using hr
    have he := AtomRun.cons (AtomStep.epsilon (p := p) (s := s) (h := h) (app := app) m
      (List.replicate n .epsilon ++ rest)) (by simpa [paddingAtoms] using hr')
    rw [advanceIndex_succ] at he
    simpa [List.replicate_succ, paddingAtoms, epsilonOutputs, nextIndex, List.append_assoc] using he

theorem epsilon_group_wrap (p s h m : Nat) (app : Nat → List Bool) (rest : List Atom)
    (hp : 0 < p) (hm : m < p) :
    AtomRun p s h app p m (List.replicate p .epsilon ++ rest) m
      (rest ++ epsilonOutputs p s m p) := by
  simpa [advanceIndex, Nat.add_mod, Nat.mod_eq_of_lt hm] using
    epsilon_run p s h m p app rest hp hm


/-- Silent packets are either a single neutral object or a full p-epsilon packet. -/
inductive SilentPacket where
  | neutral | padding
  deriving DecidableEq, Repr

def expandSilent (p : Nat) : SilentPacket → List Atom
  | .neutral => [.neutral]
  | .padding => List.replicate p .epsilon

def silentQueue (p : Nat) (xs : List SilentPacket) : List Atom :=
  xs.flatMap (expandSilent p)

def silentPaddingOutput (p s m : Nat) : List SilentPacket :=
  .padding :: List.replicate (if m = 0 then s-21*p+1 else s-21*p) .neutral

def silentEpsilonOutputs (p s m : Nat) : Nat → List SilentPacket
  | 0 => []
  | n+1 => silentPaddingOutput p s m ++ silentEpsilonOutputs p s (nextIndex p m) n

theorem silentQueue_append (p : Nat) (xs ys : List SilentPacket) :
    silentQueue p (xs ++ ys) = silentQueue p xs ++ silentQueue p ys := by
  simp [silentQueue, List.flatMap_append]

theorem expand_padding_output (p s m : Nat) :
    silentQueue p (silentPaddingOutput p s m) = paddingAtoms p s m := by
  simp [silentQueue, expandSilent, silentPaddingOutput, paddingAtoms, List.flatMap_replicate]

theorem expand_epsilon_outputs (p s m n : Nat) :
    silentQueue p (silentEpsilonOutputs p s m n) = epsilonOutputs p s m n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [silentEpsilonOutputs, epsilonOutputs, silentQueue_append, expand_padding_output, ih]

theorem atomRun_append (p s h : Nat) (app : Nat → List Bool)
    {n k m m' m'' : Nat} {xs ys zs : List Atom}
    (r : AtomRun p s h app n m xs m' ys)
    (t : AtomRun p s h app k m' ys m'' zs) :
    AtomRun p s h app (n+k) m xs m'' zs := by
  induction r with
  | zero => simpa using t
  | cons st tail ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using AtomRun.cons st (ih t)

/-- Each silent packet is traversable at unchanged phase, leaving only
complete silent packets at the end of the FIFO. -/
theorem silent_packet_run (p s h m : Nat) (app : Nat → List Bool)
    (q : SilentPacket) (rest : List Atom) (hp : 0 < p) (hm : m < p) :
    ∃ n out, AtomRun p s h app n m (expandSilent p q ++ rest) m
      (rest ++ silentQueue p out) := by
  cases q with
  | neutral =>
    refine ⟨1, List.replicate s .neutral, ?_⟩
    simpa [expandSilent, silentQueue, List.flatMap_replicate] using
      (AtomRun.cons (AtomStep.neutral (p := p) (s := s) (h := h) (app := app) m rest)
        (AtomRun.zero (p := p) (s := s) (h := h) (app := app) m (rest ++ List.replicate s .neutral)))
  | padding =>
    refine ⟨p, silentEpsilonOutputs p s m p, ?_⟩
    simpa [expandSilent, expand_epsilon_outputs] using epsilon_group_wrap p s h m app rest hp hm

/-- All silent packets ahead of an arbitrary suffix can be consumed in finite
ordinary time. No bits are consumed, the phase is restored at the boundary,
and all emitted material remains grouped behind the old suffix. -/
theorem silent_prefix_progress (p s h m : Nat) (app : Nat → List Bool)
    (qs : List SilentPacket) (rest : List Atom) (hp : 0 < p) (hm : m < p) :
    ∃ n out, AtomRun p s h app n m (silentQueue p qs ++ rest) m
      (rest ++ silentQueue p out) := by
  induction qs generalizing rest with
  | nil => exact ⟨0, [], by simpa [silentQueue] using
      (AtomRun.zero (p := p) (s := s) (h := h) (app := app) m rest)⟩
  | cons q qs ih =>
    obtain ⟨n, out, hr⟩ := silent_packet_run p s h m app q (silentQueue p qs ++ rest) hp hm
    obtain ⟨k, out', ht⟩ := ih (rest ++ silentQueue p out)
    have ht' : AtomRun p s h app k m ((silentQueue p qs ++ rest) ++ silentQueue p out) m
        ((rest ++ silentQueue p out) ++ silentQueue p out') := by
      simpa [List.append_assoc] using ht
    refine ⟨n+k, out ++ out', ?_⟩
    have hh := atomRun_append p s h app hr ht'
    simpa [silentQueue, silentQueue_append, List.flatMap_cons, List.append_assoc] using hh

theorem silentQueue_no_bits (p : Nat) (qs : List SilentPacket) : atomBits (silentQueue p qs) = [] := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have he : silentQueue p (q :: qs) = expandSilent p q ++ silentQueue p qs := rfl
    rw [he, atomBits_append, ih, List.append_nil]
    cases q <;> simp [expandSilent, atomBits, List.flatMap_replicate]


inductive Packet where
  | silent (q : SilentPacket) | bit (b : Bool)
  deriving DecidableEq, Repr

def expandPacket (p : Nat) : Packet → List Atom
  | .silent q => expandSilent p q
  | .bit b => [.bit b]

def packetQueue (p : Nat) (qs : List Packet) : List Atom := qs.flatMap (expandPacket p)

def packetBits (qs : List Packet) : List Bool := qs.flatMap fun q =>
  match q with | .bit b => [b] | .silent _ => []

theorem packetQueue_append (p : Nat) (xs ys : List Packet) :
    packetQueue p (xs ++ ys) = packetQueue p xs ++ packetQueue p ys := by
  simp [packetQueue, List.flatMap_append]

theorem packetBits_append (xs ys : List Packet) :
    packetBits (xs ++ ys) = packetBits xs ++ packetBits ys := by
  simp [packetBits, List.flatMap_append]

theorem packet_silent_expand (p : Nat) (qs : List SilentPacket) :
    packetQueue p (qs.map Packet.silent) = silentQueue p qs := by
  simp [packetQueue, silentQueue, expandPacket, List.flatMap_map]

/-- A nonempty projected word has a first bit behind a finite silent prefix. -/
theorem packet_split_first (p : Nat) (qs : List Packet) (b : Bool) (bits : List Bool)
    (hb : packetBits qs = b :: bits) :
    ∃ silent rest, qs = silent.map Packet.silent ++ (.bit b :: rest) ∧
      packetBits rest = bits ∧
      packetQueue p qs = silentQueue p silent ++ (.bit b :: packetQueue p rest) := by
  induction qs with
  | nil => simp [packetBits] at hb
  | cons q qs ih =>
    cases q with
    | bit a =>
      simp [packetBits] at hb
      obtain ⟨rfl, hb⟩ := hb
      refine ⟨[], qs, rfl, hb, ?_⟩
      rfl
    | silent a =>
      have hb' : packetBits qs = b :: bits := by simpa [packetBits] using hb
      obtain ⟨silent, rest, he, hb, hq⟩ := ih hb'
      refine ⟨a :: silent, rest, ?_, hb, ?_⟩
      · simp [he]
      · change expandSilent p a ++ packetQueue p qs = _
        rw [hq]
        simp [silentQueue, List.flatMap_cons, List.append_assoc]

def bitOutputPackets (p s m : Nat) (app : Nat → List Bool) (b : Bool) : List Packet :=
  if b then (app m).map Packet.bit ++
      (List.replicate (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) SilentPacket.neutral).map Packet.silent
  else [Packet.silent .padding] ++
      (List.replicate (if m = 0 then s-21*p+1 else s-21*p) SilentPacket.neutral).map Packet.silent

theorem bitOutputPackets_bits (p s m : Nat) (app : Nat → List Bool) (b : Bool) :
    packetBits (bitOutputPackets p s m app b) = if b then app m else [] := by
  cases b <;> simp [bitOutputPackets, packetBits, List.flatMap_append, List.flatMap_map, List.flatMap_replicate]

theorem bitOutputPackets_expand (p s m : Nat) (app : Nat → List Bool) (b : Bool) :
    packetQueue p (bitOutputPackets p s m app b) =
      if b then (app m).map Atom.bit ++ List.replicate
        (if m = 0 then s-21*(app m).length+1 else s-21*(app m).length) .neutral
      else paddingAtoms p s m := by
  cases b <;> simp [bitOutputPackets, packetQueue, expandPacket, expandSilent,
    paddingAtoms, List.flatMap_append, List.flatMap_map, List.flatMap_replicate]
  induction (app m) with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- A source bit step constructs the entire scheduler segment, including silent
progress. Its endpoint is packet-aligned and has the exact source successor. -/
theorem packet_source_step (p s h m : Nat) (app : Nat → List Bool)
    (qs : List Packet) (b : Bool) (bits : List Bool) (hp : 0 < p) (hm : m < p)
    (hbits : packetBits qs = b :: bits) (hordinary : b = true → m ≠ h) :
    ∃ n qs', AtomRun p s h app (n+1) m (packetQueue p qs) ((m+1)%p) (packetQueue p qs') ∧
      packetBits qs' = bits ++ (if b then app m else []) := by
  obtain ⟨silent, rest, he, hrest, hqueue⟩ := packet_split_first p qs b bits hbits
  obtain ⟨n, out, hr⟩ := silent_prefix_progress p s h m app silent (.bit b :: packetQueue p rest) hp hm
  let suffix := packetQueue p rest ++ silentQueue p out
  have hr' : AtomRun p s h app n m (packetQueue p qs) m (.bit b :: suffix) := by
    simpa [hqueue, suffix] using hr
  let qs' := rest ++ out.map Packet.silent ++ bitOutputPackets p s m app b
  have hq : packetQueue p qs' = suffix ++ packetQueue p (bitOutputPackets p s m app b) := by
    simp [qs', suffix, packetQueue_append, packet_silent_expand, List.append_assoc]
  have st : AtomStep p s h app m (.bit b :: suffix) ((m+1)%p) (packetQueue p qs') := by
    rw [hq, bitOutputPackets_expand]
    cases b with
    | false => simpa [paddingAtoms] using AtomStep.zero (p := p) (s := s) (h := h) (app := app) m suffix
    | true => simpa using AtomStep.one (p := p) (s := s) (h := h) (app := app) m suffix (hordinary rfl)
  have run := atomRun_append p s h app hr' (AtomRun.cons st (AtomRun.zero _ _))
  refine ⟨n, qs', run, ?_⟩
  have hs : packetBits (out.map Packet.silent) = [] := by
    simp [packetBits, List.flatMap_map]
  simp [qs', packetBits_append, bitOutputPackets_bits, hrest, hs]


/-- A source computation with the firing transition intentionally excluded. -/
inductive CyclicQuietRun (p h : Nat) (app : Nat → List Bool) : Nat → Nat → List Bool → Nat → List Bool → Prop where
  | zero (m bits) : CyclicQuietRun p h app 0 m bits m bits
  | cons {n m m' bits'} (b : Bool) (tail : List Bool)
      (ordinary : b = true → m ≠ h)
      (run : CyclicQuietRun p h app n ((m+1)%p) (tail ++ (if b then app m else [])) m' bits') :
      CyclicQuietRun p h app (n+1) m (b :: tail) m' bits'

theorem cyclic_quiet_packet_run (p s h m m' n : Nat) (app : Nat → List Bool)
    (bits bits' : List Bool) (qs : List Packet) (hp : 0 < p) (hm : m < p)
    (hbits : packetBits qs = bits) (r : CyclicQuietRun p h app n m bits m' bits') :
    ∃ k qs', AtomRun p s h app k m (packetQueue p qs) m' (packetQueue p qs') ∧
      packetBits qs' = bits' := by
  induction r generalizing qs with
  | zero => exact ⟨0, qs, AtomRun.zero _ _, hbits⟩
  | @cons n m m' bits' b tail ordinary run ih =>
    obtain ⟨k, middle, hr, hb⟩ := packet_source_step p s h m app qs b tail hp hm hbits ordinary
    obtain ⟨j, final, ht, hf⟩ := ih middle (Nat.mod_lt _ hp) hb
    exact ⟨(k+1)+j, final, atomRun_append p s h app hr ht, hf⟩

/-- Move the silent prefix of an aligned firing configuration and stop before
executing the exceptional one-transition. -/
theorem packet_firing_frontier (p s h : Nat) (app : Nat → List Bool)
    (qs : List Packet) (tail : List Bool) (hp : 0 < p) (hh : h < p)
    (hb : packetBits qs = true :: tail) :
    ∃ n rest, AtomRun p s h app n h (packetQueue p qs) h (.bit true :: rest) ∧
      atomBits rest = tail := by
  obtain ⟨silent, rest, he, hbits, hqueue⟩ := packet_split_first p qs true tail hb
  obtain ⟨n, out, hr⟩ := silent_prefix_progress p s h h app silent (.bit true :: packetQueue p rest) hp hh
  refine ⟨n, packetQueue p rest ++ silentQueue p out, ?_, ?_⟩
  · simpa [hqueue] using hr
  · rw [atomBits_append, silentQueue_no_bits, List.append_nil]
    have hpbits : ∀ xs : List Packet, atomBits (packetQueue p xs) = packetBits xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons q xs ih =>
        have heq : packetQueue p (q :: xs) = expandPacket p q ++ packetQueue p xs := rfl
        rw [heq, atomBits_append, ih]
        cases q with
        | bit b => simp [expandPacket, atomBits, packetBits]
        | silent q =>
          cases q <;> simp [expandPacket, expandSilent, atomBits, packetBits, List.flatMap_replicate]
    simpa [hpbits] using hbits


def startupPackets (s p : Nat) (seed : List Bool) : List Packet :=
  seed.map Packet.bit ++
    (List.replicate ((s+4-(21*seed.length+20*p))*s) SilentPacket.neutral).map Packet.silent

theorem startupPackets_expand (p s : Nat) (seed : List Bool) :
    packetQueue p (startupPackets s p seed) =
      seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral := by
  simp [startupPackets, packetQueue, expandPacket, expandSilent, List.flatMap_append,
    List.flatMap_map, List.flatMap_replicate]
  induction seed with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem startupPackets_bits (p s : Nat) (seed : List Bool) :
    packetBits (startupPackets s p seed) = seed := by
  simp [startupPackets, packetBits, List.flatMap_append, List.flatMap_map, List.flatMap_replicate]

/-- From a source quiet computation, derive the atomic run and compose with
exact startup and physical execution. -/
theorem startup_cyclic_quiet_physical (p s h n m : Nat) (seed bits : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hs : 21*p ≤ s)
    (hseed : seed ≠ []) (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (r : CyclicQuietRun p h app n 0 seed m bits) :
    ∃ k qs steps final,
      AtomRun p s h app k 0
        (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral)
        m (packetQueue p qs) ∧ packetBits qs = bits ∧
      fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
        ((word p s h seed app).drop (20*p)) final ∧
      atomRepresents (word p s h seed app) p m (packetQueue p qs) final := by
  obtain ⟨k, qs, hr, hb⟩ := cyclic_quiet_packet_run p s h 0 m n app seed bits
    (startupPackets s p seed) hp (by omega) (startupPackets_bits p s seed) r
  have hr' : AtomRun p s h app k 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral)
      m (packetQueue p qs) := by simpa [startupPackets_expand] using hr
  obtain ⟨steps, final, hf, rep⟩ := startup_then_atom_run p s h seed app k m
    (packetQueue p qs) hp hs hseed hsize hbound hzero hr'
  exact ⟨k, qs, steps, final, hr', hb, hf, rep⟩

/-- The source first-firing configuration yields the physical frontier, but
the exceptional transition is not taken. -/
theorem startup_cyclic_firing_frontier (p s h n : Nat) (seed tail : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : h < p) (hs : 21*p ≤ s)
    (hseed : seed ≠ []) (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ [])
    (r : CyclicQuietRun p h app n 0 seed h (true :: tail)) :
    ∃ k rest steps,
      AtomRun p s h app k 0
        (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral)
        h (.bit true :: rest) ∧ atomBits rest = tail ∧
      fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
        ((word p s h seed app).drop (20*p))
        ((atomQueue (word p s h seed app) (.bit true :: rest)).drop (phase p h)) := by
  obtain ⟨k, qs, hr, hb⟩ := cyclic_quiet_packet_run p s h 0 h n app seed (true :: tail)
    (startupPackets s p seed) hp (by omega) (startupPackets_bits p s seed) r
  obtain ⟨j, rest, ht, hbits⟩ := packet_firing_frontier p s h app qs tail hp hh hb
  have hall : AtomRun p s h app (k+j) 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral)
      h (.bit true :: rest) := by
    simpa [startupPackets_expand] using atomRun_append p s h app hr ht
  obtain ⟨steps, hf⟩ := startup_to_firing_frontier p s h seed app (k+j) rest
    hp hs hseed hsize hbound hzero hall
  exact ⟨k+j, rest, steps, hall, hbits, hf⟩


def AtomFires (h m : Nat) (xs : List Atom) : Prop := m = h ∧ ∃ rest, xs = .bit true :: rest

theorem atom_frontier_stuck (p s h : Nat) (app : Nat → List Bool)
    (m m' : Nat) (xs ys : List Atom) (hf : AtomFires h m xs) :
    ¬ AtomStep p s h app m xs m' ys := by
  obtain ⟨rfl, rest, rfl⟩ := hf
  intro hs
  cases hs with
  | one _ hne => exact hne rfl

theorem atom_step_deterministic (p s h : Nat) (app : Nat → List Bool)
    (m m₁ m₂ : Nat) (xs ys zs : List Atom)
    (a : AtomStep p s h app m xs m₁ ys) (b : AtomStep p s h app m xs m₂ zs) :
    m₁ = m₂ ∧ ys = zs := by
  cases a <;> cases b <;> simp_all

theorem atom_run_deterministic (p s h : Nat) (app : Nat → List Bool)
    {n m m₁ m₂ : Nat} {xs ys zs : List Atom}
    (a : AtomRun p s h app n m xs m₁ ys) (b : AtomRun p s h app n m xs m₂ zs) :
    m₁ = m₂ ∧ ys = zs := by
  induction a generalizing m₂ zs with
  | zero => cases b; exact ⟨rfl, rfl⟩
  | @cons n m m₁ m₂ xs ys zs st tail ih =>
    cases b with
    | cons st' tail' =>
      obtain ⟨rfl, rfl⟩ := atom_step_deterministic p s h app _ _ _ _ _ _ st st'
      exact ih tail'

theorem atom_run_prefix_can_step (p s h : Nat) (app : Nat → List Bool)
    {n m m' : Nat} {xs ys : List Atom} (r : AtomRun p s h app n m xs m' ys)
    (k : Nat) (hk : k < n) :
    ∃ midPhase midQueue nextPhase nextQueue,
      AtomRun p s h app k m xs midPhase midQueue ∧
      AtomStep p s h app midPhase midQueue nextPhase nextQueue := by
  induction r generalizing k with
  | zero => omega
  | @cons n m m₁ m₂ xs ys zs st tail ih =>
    cases k with
    | zero => exact ⟨m, xs, m₁, ys, AtomRun.zero _ _, st⟩
    | succ k =>
      obtain ⟨q, queue, q', queue', pre, next⟩ := ih k (by omega)
      exact ⟨q, queue, q', queue', AtomRun.cons st pre, next⟩

/-- Every strict prefix of an ordinary run is nonfiring, including any other
scheduler run of the same length from the same starting queue. -/
theorem atom_run_no_earlier_firing (p s h : Nat) (app : Nat → List Bool)
    {n m m' : Nat} {xs ys : List Atom} (r : AtomRun p s h app n m xs m' ys)
    (k : Nat) (hk : k < n) {q : Nat} {queue : List Atom}
    (pre : AtomRun p s h app k m xs q queue) : ¬ AtomFires h q queue := by
  obtain ⟨q', queue', q'', queue'', rpre, st⟩ := atom_run_prefix_can_step p s h app r k hk
  obtain ⟨rfl, rfl⟩ := atom_run_deterministic p s h app pre rpre
  intro hf
  exact atom_frontier_stuck p s h app _ _ _ _ hf st


/-- Any two reachable atomic firing frontiers from the same start coincide,
including their step counts; no alternative scheduler is assumed. -/
theorem atom_firing_frontier_unique (p s h : Nat) (app : Nat → List Bool)
    {n k m q q' : Nat} {xs ys zs : List Atom}
    (a : AtomRun p s h app n m xs q ys) (b : AtomRun p s h app k m xs q' zs)
    (fa : AtomFires h q ys) (fb : AtomFires h q' zs) :
    n = k ∧ q = q' ∧ ys = zs := by
  have hn : ¬ n < k := by
    intro hlt
    exact atom_run_no_earlier_firing p s h app b n hlt a fa
  have hk : ¬ k < n := by
    intro hlt
    exact atom_run_no_earlier_firing p s h app a k hlt b fb
  have eq : n = k := by omega
  subst k
  obtain ⟨rfl, rfl⟩ := atom_run_deterministic p s h app a b
  exact ⟨rfl, rfl, rfl⟩


/-- If a source has an ordinary next bit, any packet-aligned realization
can make at least one scheduler step. -/
theorem packet_source_progress (p s h m : Nat) (app : Nat → List Bool)
    (qs : List Packet) (b : Bool) (tail : List Bool) (hp : 0 < p) (hm : m < p)
    (hb : packetBits qs = b :: tail) (ordinary : b = true → m ≠ h) :
    ∃ m' xs, AtomStep p s h app m (packetQueue p qs) m' xs := by
  obtain ⟨n, next, run, _⟩ := packet_source_step p s h m app qs b tail hp hm hb ordinary
  cases run with
  | cons st run => exact ⟨_, _, st⟩

/-- An actual finite ordinary scheduler run to firing, aligned with a source
quiet prefix, cannot fire while that source configuration has a quiet next bit.
The only other case, an empty source word, is deliberately not excluded. -/
theorem aligned_firing_reflects_or_empty (p s h m : Nat) (app : Nat → List Bool)
    (qs : List Packet) (bits : List Bool) (hp : 0 < p) (hm : m < p)
    (hb : packetBits qs = bits) {n q : Nat} {xs : List Atom}
    (run : AtomRun p s h app n m (packetQueue p qs) q xs) (fire : AtomFires h q xs) :
    bits = [] ∨ (∃ tail, bits = true :: tail ∧ m = h) ∨
      ∃ b tail, bits = b :: tail ∧ (b = false ∨ m ≠ h) ∧ 0 < n := by
  cases bits with
  | nil => exact Or.inl rfl
  | cons b tail =>
    by_cases hf : b = true ∧ m = h
    · exact Or.inr (Or.inl ⟨tail, by simp [hf.1], hf.2⟩)
    · right; right
      have hord : b = true → m ≠ h := by intro he eq; exact hf ⟨he, eq⟩
      have hn : 0 < n := by
        cases n with
        | succ n => omega
        | zero =>
          cases run
          obtain ⟨m', xs', st⟩ := packet_source_progress p s h m app qs b tail hp hm hb hord
          exact False.elim (atom_frontier_stuck p s h app _ _ _ _ fire st)
      refine ⟨b, tail, rfl, ?_, hn⟩
      cases b <;> simp_all


theorem packetQueue_bits (p : Nat) (xs : List Packet) :
    atomBits (packetQueue p xs) = packetBits xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have heq : packetQueue p (q :: xs) = expandPacket p q ++ packetQueue p xs := rfl
    rw [heq, atomBits_append, ih]
    cases q with
    | bit b => simp [expandPacket, atomBits, packetBits]
    | silent q =>
      cases q <;> simp [expandPacket, expandSilent, atomBits, packetBits, List.flatMap_replicate]

theorem atom_step_empty_bits (p s h : Nat) (app : Nat → List Bool)
    {m m' : Nat} {xs ys : List Atom} (st : AtomStep p s h app m xs m' ys)
    (hb : atomBits xs = []) : atomBits ys = [] := by
  cases st with
  | neutral rest =>
    simp only [atomBits, List.flatMap_cons] at hb
    simpa [atomBits, List.flatMap_append, List.flatMap_replicate] using hb
  | epsilon rest =>
    simp only [atomBits, List.flatMap_cons] at hb
    simpa [atomBits, List.flatMap_append, List.flatMap_replicate] using hb
  | zero rest => simp [atomBits] at hb
  | one rest ne => simp [atomBits] at hb

theorem atom_run_empty_bits (p s h : Nat) (app : Nat → List Bool)
    {n m m' : Nat} {xs ys : List Atom} (r : AtomRun p s h app n m xs m' ys)
    (hb : atomBits xs = []) : atomBits ys = [] := by
  induction r with
  | zero => exact hb
  | cons st tail ih => exact ih (atom_step_empty_bits p s h app st hb)

theorem atom_empty_never_fires (p s h : Nat) (app : Nat → List Bool)
    {n m m' : Nat} {xs ys : List Atom} (r : AtomRun p s h app n m xs m' ys)
    (hb : atomBits xs = []) : ¬ AtomFires h m' ys := by
  intro ⟨_, rest, he⟩
  have h := atom_run_empty_bits p s h app r hb
  simp [he, atomBits] at h

theorem atomRun_split (p s h : Nat) (app : Nat → List Bool)
    {n m m' : Nat} {xs ys : List Atom} (r : AtomRun p s h app n m xs m' ys)
    (k : Nat) (hk : k ≤ n) :
    ∃ q mid, AtomRun p s h app k m xs q mid ∧ AtomRun p s h app (n-k) q mid m' ys := by
  induction r generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact ⟨_, _, AtomRun.zero _ _, AtomRun.zero _ _⟩
  | @cons n m m₁ m₂ xs ys zs st tail ih =>
    cases k with
    | zero => exact ⟨m, xs, AtomRun.zero _ _, by simpa using AtomRun.cons st tail⟩
    | succ k =>
      obtain ⟨q, mid, pre, post⟩ := ih k (by omega)
      exact ⟨q, mid, AtomRun.cons st pre, by simpa using post⟩

/-- Reflection: a reachable ordinary atomic firing frontier forces an actual
finite quiet cyclic prefix ending at its first firing. The scheduler need not
be supplied by the source. -/
theorem packet_firing_reflection (p s h : Nat) (app : Nat → List Bool) (hp : 0 < p)
    (n : Nat) : ∀ (m : Nat) (qs : List Packet) (q : Nat) (xs : List Atom),
    m < p → AtomRun p s h app n m (packetQueue p qs) q xs → AtomFires h q xs →
    ∃ t tail, CyclicQuietRun p h app t m (packetBits qs) h (true :: tail) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m qs q xs hm run fire
    cases hb : packetBits qs with
    | nil =>
      exact False.elim (atom_empty_never_fires p s h app run (by rw [packetQueue_bits, hb]) fire)
    | cons b tail =>
      by_cases hf : b = true ∧ m = h
      · obtain ⟨rfl, rfl⟩ := hf
        exact ⟨0, tail, by simpa [hb] using CyclicQuietRun.zero (p := p) (h := m) (app := app) m (true :: tail)⟩
      · have ord : b = true → m ≠ h := by intro eb em; exact hf ⟨eb, em⟩
        obtain ⟨k, qs', seg, hbits⟩ := packet_source_step p s h m app qs b tail hp hm hb ord
        have hle : k+1 ≤ n := by
          by_cases hle : k+1 ≤ n
          · exact hle
          · have hlt : n < k+1 := by omega
            have nf := atom_run_no_earlier_firing p s h app seg n hlt run
            exact False.elim (nf fire)
        obtain ⟨mid, queue, pre, post⟩ := atomRun_split p s h app run (k+1) hle
        obtain ⟨heq, hqueue⟩ := atom_run_deterministic p s h app pre seg
        subst mid
        subst queue
        obtain ⟨t, rest, source⟩ := ih (n-(k+1)) (by omega) ((m+1)%p) qs' q xs
          (Nat.mod_lt _ hp) post fire
        refine ⟨t+1, rest, ?_⟩
        apply CyclicQuietRun.cons b tail ord
        simpa [hbits] using source


/-- A direct reflection from the exact startup atomic queue. -/
theorem startup_atomic_firing_reflection (p s h n q : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (xs : List Atom)
    (run : AtomRun p s h app n 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral) q xs)
    (fire : AtomFires h q xs) :
    ∃ t tail, CyclicQuietRun p h app t 0 seed h (true :: tail) := by
  have run' : AtomRun p s h app n 0 (packetQueue p (startupPackets s p seed)) q xs := by
    simpa [startupPackets_expand] using run
  have reflect := packet_firing_reflection p s h app hp n 0 (startupPackets s p seed) q xs
    (by omega) run' fire
  simpa [startupPackets_bits] using reflect

/-- First-firing equivalence at the scheduler frontier. The physical production
of the exceptional row is not executed by either side of this statement. -/
theorem startup_firing_iff (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hh : h < p) :
    (∃ t tail, CyclicQuietRun p h app t 0 seed h (true :: tail)) ↔
    (∃ n xs, AtomRun p s h app n 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral) h xs ∧
      AtomFires h h xs) := by
  constructor
  · rintro ⟨t, tail, source⟩
    obtain ⟨k, qs, run, hb⟩ := cyclic_quiet_packet_run p s h 0 h t app seed (true :: tail)
      (startupPackets s p seed) hp (by omega) (startupPackets_bits p s seed) source
    obtain ⟨j, rest, last, _⟩ := packet_firing_frontier p s h app qs tail hp hh hb
    refine ⟨k+j, .bit true :: rest, ?_, ⟨rfl, rest, rfl⟩⟩
    simpa [startupPackets_expand] using atomRun_append p s h app run last
  · rintro ⟨n, xs, run, fire⟩
    exact startup_atomic_firing_reflection p s h n h seed app hp xs run fire


/-- Unrestricted cyclic computation: in particular the exceptional transition
would append app h, and is a genuine step here. -/
inductive SourceRun (p : Nat) (app : Nat → List Bool) : Nat → Nat → List Bool → Nat → List Bool → Prop where
  | zero (m bits) : SourceRun p app 0 m bits m bits
  | cons {n m m' bits'} (b : Bool) (tail : List Bool)
      (run : SourceRun p app n ((m+1)%p) (tail ++ (if b then app m else [])) m' bits') :
      SourceRun p app (n+1) m (b :: tail) m' bits'

def SourceNoEarlier (p h : Nat) (app : Nat → List Bool) (n m : Nat) (bits : List Bool) : Prop :=
  ∀ k, k < n → ∀ q xs, SourceRun p app k m bits q xs →
    ¬ (q = h ∧ ∃ tail, xs = true :: tail)

theorem quiet_to_source (p h : Nat) (app : Nat → List Bool)
    {n m m' : Nat} {bits bits' : List Bool} (r : CyclicQuietRun p h app n m bits m' bits') :
    SourceRun p app n m bits m' bits' := by
  induction r with
  | zero => exact SourceRun.zero _ _
  | cons b tail ordinary run ih => exact SourceRun.cons b tail ih

/-- A standard unrestricted source run with no earlier firing induces the
quiet run used by the physical compiler, rather than assuming a scheduler. -/
theorem source_no_earlier_to_quiet (p h : Nat) (app : Nat → List Bool)
    {n m m' : Nat} {bits bits' : List Bool} (r : SourceRun p app n m bits m' bits')
    (safe : SourceNoEarlier p h app n m bits) : CyclicQuietRun p h app n m bits m' bits' := by
  induction r with
  | zero => exact CyclicQuietRun.zero _ _
  | @cons n m m' bits' b tail run ih =>
    have ord : b = true → m ≠ h := by
      intro eb em
      apply safe 0 (by omega) m (b :: tail) (SourceRun.zero _ _)
      exact ⟨em, tail, by simp [eb]⟩
    have safe' : SourceNoEarlier p h app n ((m+1)%p) (tail ++ (if b then app m else [])) := by
      intro k hk q xs pref
      apply safe (k+1) (by omega) q xs
      exact SourceRun.cons b tail pref
    exact CyclicQuietRun.cons b tail ord (ih safe')


theorem source_run_deterministic (p : Nat) (app : Nat → List Bool)
    {n m q q' : Nat} {bits xs ys : List Bool}
    (a : SourceRun p app n m bits q xs) (b : SourceRun p app n m bits q' ys) :
    q = q' ∧ xs = ys := by
  induction a generalizing q' ys with
  | zero => cases b; exact ⟨rfl, rfl⟩
  | cons bit tail run ih =>
    cases b with
    | cons bit' tail' run' => exact ih run'

theorem quiet_source_no_earlier (p h : Nat) (app : Nat → List Bool)
    {n m q : Nat} {bits xs : List Bool} (r : CyclicQuietRun p h app n m bits q xs) :
    SourceNoEarlier p h app n m bits := by
  induction r with
  | zero => intro k hk; omega
  | @cons n m m' bits' b tail ordinary run ih =>
    intro k hk q xs pref
    cases k with
    | zero =>
      cases pref
      intro ⟨he, rest, hw⟩
      have hb : b = true := by cases hw; rfl
      exact ordinary hb he
    | succ k =>
      cases pref with
      | cons b' tail' pref' => exact ih k (by omega) _ _ pref'

/-- Equivalence with the usual unrestricted cyclic computation, including its
strict no-earlier-firing condition. Neither side executes the firing step. -/
theorem startup_first_firing_iff (p s h : Nat) (seed : List Bool) (app : Nat → List Bool)
    (hp : 0 < p) (hh : h < p) :
    (∃ t tail, SourceRun p app t 0 seed h (true :: tail) ∧ SourceNoEarlier p h app t 0 seed) ↔
    (∃ n xs, AtomRun p s h app n 0
      (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral) h xs ∧
      AtomFires h h xs) := by
  rw [← startup_firing_iff p s h seed app hp hh]
  constructor
  · rintro ⟨t, tail, run, safe⟩
    exact ⟨t, tail, source_no_earlier_to_quiet p h app run safe⟩
  · rintro ⟨t, tail, run⟩
    exact ⟨t, tail, quiet_to_source p h app run, quiet_source_no_earlier p h app run⟩


/-- Preservation and reflection together, with exact physical startup and no
spurious earlier scheduler firing. The physical endpoint is the cut before
exceptional traversal, not a post-firing configuration. -/
theorem startup_first_firing_physical_iff (p s h : Nat) (seed : List Bool)
    (app : Nat → List Bool) (hp : 0 < p) (hh : h < p) (hs : 21*p ≤ s)
    (hseed : seed ≠ []) (hsize : 21*seed.length + 20*p + 1 ≤ s+4)
    (hbound : ∀ i, 21*(app i).length ≤ s) (hzero : app 0 ≠ []) :
    (∃ t tail, SourceRun p app t 0 seed h (true :: tail) ∧ SourceNoEarlier p h app t 0 seed) ↔
    (∃ n rest steps,
      AtomRun p s h app n 0
        (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral)
        h (.bit true :: rest) ∧
      (∀ k, k < n → ∀ q xs, AtomRun p s h app k 0
        (seed.map Atom.bit ++ List.replicate ((s+4-(21*seed.length+20*p))*s) .neutral)
        q xs → ¬ AtomFires h q xs) ∧
      fifoRun (20*p) (binaryProduction (word p s h seed app)) steps
        ((word p s h seed app).drop (20*p))
        ((atomQueue (word p s h seed app) (.bit true :: rest)).drop (phase p h))) := by
  constructor
  · rintro ⟨t, tail, run, safe⟩
    have quiet := source_no_earlier_to_quiet p h app run safe
    obtain ⟨n, rest, steps, sched, _, physical⟩ := startup_cyclic_firing_frontier p s h t
      seed tail app hp hh hs hseed hsize hbound hzero quiet
    refine ⟨n, rest, steps, sched, ?_, physical⟩
    intro k hk q xs pref
    exact atom_run_no_earlier_firing p s h app sched k hk pref
  · rintro ⟨n, rest, steps, sched, _, _⟩
    apply (startup_first_firing_iff p s h seed app hp hh).2
    exact ⟨n, .bit true :: rest, sched, ⟨rfl, rest, rfl⟩⟩

#print axioms startup_first_firing_physical_iff
#print axioms startup_first_firing_iff
#print axioms quiet_source_no_earlier
#print axioms source_no_earlier_to_quiet
#print axioms quiet_to_source
#print axioms startup_firing_iff
#print axioms startup_atomic_firing_reflection
#print axioms packet_firing_reflection
#print axioms atom_empty_never_fires
#print axioms aligned_firing_reflects_or_empty
#print axioms packet_source_progress
#print axioms atom_firing_frontier_unique
#print axioms atom_run_no_earlier_firing
#print axioms atom_run_deterministic
#print axioms startup_cyclic_firing_frontier
#print axioms startup_cyclic_quiet_physical
#print axioms cyclic_quiet_packet_run
#print axioms packet_firing_frontier
#print axioms packet_source_step
#print axioms packet_split_first
#print axioms silent_prefix_progress
#print axioms silentQueue_no_bits
#print axioms epsilon_run
#print axioms epsilon_group_wrap
end NearyPCP4.Table1
