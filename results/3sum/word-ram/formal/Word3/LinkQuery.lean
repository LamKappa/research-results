import Word3.LinkBuild

/-! A length lookup and a head lookup use the same built directory.
Querying a missing key returns zero, and does not allocate a node. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

def endAt (B d N : ℕ) := past B (1 + N*d + d)

structure Placed (D : Device) (C B d N : ℕ) (code : ℕ → ℕ) (t : Directory) (m : Store) : Prop where
  slots : Slots D C N
  sep : C + 2*(N+1) ≤ B
  room : enough D B (1+N*d+d)
  index : Index C B d N code 0 t m

theorem Placed.lift (h : Placed D C B d N code t m)
    (hf : ∀ i, C ≤ i → i < endAt B d N → n i = m i) : Placed D C B d N code t n := by
  have hs := h.sep
  have ht : t.top ≤ 1+N*d := by simpa using h.index.cap
  exact ⟨h.slots,hs,h.room,h.index.transfer
    (fun i hi he => hf i (by omega) (by unfold past edge at he;unfold endAt past edge;omega))
    (fun i hi he => hf i hi (by unfold endAt past edge;omega))⟩

structure Lookup (B C d z : ℕ) (t : Directory) (m : Store) : Prop where
  base : m 0 = B
  top : m 1 = t.top
  key : m 2 = z
  depth : m 3 = d
  links : m 17 = C

def count := Code.seq Trie.get (tmp.assign 5 oldLen)
def getTime (d : ℕ) := 400+1989*d
def countTime (d : ℕ) := 600+1989*d

theorem head_end (h : Placed D C B d N code t m) (k : Lookup B C d z t m)
    (hz : z < 2^d) (hw : z ≤ D.limit) :
    tmp.Ends D Trie.get m (getTime d) fun n =>
      n 5 = heads N code 0 z ∧ n 0 = m 0 ∧ n 1 = m 1 ∧ ∀ j ≥ 6, n j = m j := by
  have hc : t.top ≤ 1+N*d := by simpa using h.index.cap
  have hr : Request D B t z d m :=
    ⟨h.room.widen (by omega),h.index.valid,k.base,k.top,k.key,k.depth,hw,hz⟩
  have hs : (value B d t m z).natAbs ≤ D.limit := by
    rw [h.index.data z hz]
    exact (heads_goal h.slots.bound d code).fits _ (Nat.zero_le _) z hz
  exact (lookup hr hs).imp (fun _ v => ⟨v.1.trans (h.index.data z hz),v.2⟩)

theorem count_end (h : Placed D C B d N code t m) (k : Lookup B C d z t m)
    (hz : z < 2^d) (hw : z ≤ D.limit) :
    tmp.Ends D count m (countTime d) fun n =>
      n 5 = ((entries N code 0 z).length:ℤ) ∧ n 0 = m 0 ∧ n 1 = m 1 ∧
        ∀ j ≥ 6, n j = m j := by
  obtain ⟨n,rn,h5,h0,h1,ho⟩ := head_end h k hz hw
  have hc : n 17 = C := (ho 17 (by decide)).trans k.links
  have hchain := h.index.chains z hz
  have hptr := ptr_bound hchain
  have hh := h.slots.loc hptr
  have he := addr_good h.slots hc hptr 5 (by decide) h5
  have hlen : (entries N code 0 z).length ≤ D.limit :=
    (size _ _ _ _).trans ((Nat.sub_le N 0).trans h.slots.bound)
  have hr : n (row C (head (entries N code 0 z))) = ((entries N code 0 z).length:ℤ) :=
    (ho _ (by omega)).trans (length_at hchain h.index.nil)
  have hd := (he.load (by omega) (by omega) hlen hr).move (by omega : 5 < D.words)
    (by simp [tmp,Temp.span,Term.height,addr,num];omega)
  refine ((rn.seq hd).le (by simp [getTime,countTime,Term.charge,addr,num];omega)).ends
    ⟨set_same ..,(set_ne _ _ (by decide : 0 ≠ 5)).trans h0,
      (set_ne _ _ (by decide : 1 ≠ 5)).trans h1,fun j hj => ?_⟩
  exact (set_ne _ _ (by omega)).trans (ho j hj)

def readout (length : Bool) := if length then count else Trie.get
def answer (length : Bool) (xs : List ℕ) := if length then xs.length else head xs

theorem readout_run (h : Placed D C B d N code t m) (k : Lookup B C d z t m)
    (hz : z < 2^d) (hw : z ≤ D.limit) (length : Bool) :
    Achieves D (readout length) m (countTime d) fun n =>
      n 5 = (answer length (entries N code 0 z):ℤ) ∧ n 0 = m 0 ∧ n 1 = m 1 ∧
      ∀ j ≥ 16, n j = m j := by
  have he : tmp.Ends D (readout length) m (countTime d) fun n =>
      n 5 = (answer length (entries N code 0 z):ℤ) ∧ n 0 = m 0 ∧ n 1 = m 1 ∧
      ∀ j ≥ 6, n j = m j := by
    cases length
    · exact (head_end h k hz hw).le (by unfold countTime getTime;omega)
    · exact count_end h k hz hw
  apply he.exec.imp
  rintro n ⟨v,⟨h5,h0,h1,ho⟩,hg⟩
  exact ⟨(hg 5 (.inl (by decide))).trans h5,(hg 0 (.inl (by decide))).trans h0,
    (hg 1 (.inl (by decide))).trans h1,fun j hj => (hg _ (.inr hj)).trans (ho _ (by omega))⟩

end Word3.Probe.Link
