import Word3.LinkLists

/-! Memory for a sparse occurrence directory. The source table is read
only. At base C we keep a sentinel and one (suffix length, next ID) pair
per occurrence. A trie word contains just the first occurrence ID. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

structure Space (D : Device) (s C B d N : ℕ) : Prop where
  tree : Batch.Room D s B d N
  start : 18 ≤ s
  records : s + 2*N ≤ C
  slots : C + 2*(N+1) ≤ B

structure Slots (D : Device) (C N : ℕ) : Prop where
  start : 18 ≤ C
  stop : C + 2*(N+1) ≤ D.words
  width : D.words ≤ D.limit

theorem Space.ok (h : Space D s C B d N) : Slots D C N := by
  have hl := h.start
  have hs := h.records
  obtain ⟨hb,_,hw⟩ := h.tree.high
  exact ⟨by omega,h.slots.trans hb,hw⟩

theorem Slots.bound (h : Slots D C N) : N ≤ D.limit := by
  obtain ⟨_,_,_⟩ := h
  omega

theorem Slots.loc (h : Slots D C N) (hi : i ≤ N) :
    18 ≤ row C i ∧ row C i + 1 < D.words := by
  obtain ⟨_,_,_⟩ := h
  unfold row
  omega

theorem Space.lower (h : Space D s C B d N) : C ≤ B :=
  (Nat.le_add_right _ _).trans h.slots

theorem labels_data (h : Slots D C N) (hcode : ∀ j < N, code j < 2^d)
    (hsmall : ∀ j < N, code j ≤ D.limit) : Batch.Data D d N code label :=
  ⟨hcode,hsmall,fun j hj => by rw [label,Int.natAbs_natCast];exact Nat.le_trans hj h.bound⟩

def Outside (C B d N : ℕ) (j : ℕ) : Prop :=
  18 ≤ j ∧ (j < C ∨ C + 2*(N+1) ≤ j) ∧ (j < B ∨ Batch.span B N d ≤ j)

def Frame (C B d N : ℕ) (m n : Store) := ∀ j, Outside C B d N j → n j = m j

theorem Frame.trans {q : Store} (h : Frame C B d N m n) (g : Frame C B d N n q) :
    Frame C B d N m q := fun j hj => (g j hj).trans (h j hj)

theorem Frame.source (h : Frame C B d N m n) (hs : Space D s C B d N)
    (init : Batch.Installed m s N code label) : Batch.Installed n s N code label := by
  have h1 := hs.start
  have h2 := hs.records
  have h3 := hs.lower
  intro j hj
  rw [h _ (by unfold Outside;omega),h _ (by unfold Outside;omega)]
  exact init j hj

structure Index (C B d N : ℕ) (code : ℕ → ℕ) (i : ℕ) (t : Directory) (m : Store) : Prop where
  valid : Holds B t m
  cap : t.top+i*d ≤ 1+N*d
  data : ∀ z < 2^d, value B d t m z = heads N code i z
  nil : m C = 0
  chains : ∀ z < 2^d, Chain C N m (entries N code i z)

theorem Index.transfer (h : Index C B d N code i t m) (ht : region B t m n)
    (hc : ∀ j, C ≤ j → j < C+2*(N+1) → n j = m j) :
    Index C B d N code i t n :=
  ⟨h.valid.of_region ht,h.cap,fun z hz => (ht.data _).trans (h.data z hz),
    (hc C le_rfl (by omega)).trans h.nil,fun z hz => (h.chains z hz).frame hc⟩

theorem Index.from (h : Index C B d N code i t m) (hc : C ≤ B)
    (he : ∀ j ≥ C, n j = m j) : Index C B d N code i t n :=
  h.transfer (fun _ hj _ => he _ (hc.trans hj)) (fun _ hj _ => he _ hj)

structure Live (C B d s N : ℕ) (code : ℕ → ℕ) (m : Store) (i : ℕ) (n : Store) : Prop where
  desc : ∃ t, Index C B d N code i t n ∧ Batch.Args B d s i t n
  links : n 17 = C
  frame : Frame C B d N m n

end Word3.Probe.Link
