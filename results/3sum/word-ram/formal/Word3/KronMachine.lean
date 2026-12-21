import Word3.KronAlgebra

/-! Register updates and frames used by all three transform calls. -/

namespace Word3.Kron

open Word3.Ram

variable {I m n z : Store} {s w r i j a b c lo hi N R : ℕ} {x : ℤ}

theorem run_const (hd : i < s) (hw : x.natAbs ≤ w) :
    Run I r s w (.atom (.const i x)) m (Ram.set m i x) 16 := .atom hd hw

theorem run_nat (hd : i < s) (ha : a ≤ w) :
    Run I r s w (.atom (.const i (a : ℤ))) m (Ram.set m i (a : ℤ)) 16 :=
  run_const hd (by rwa [Int.natAbs_natCast])

theorem run_copy (hd : i < s) (hj : j < s) (hx : m j = x) (hw : x.natAbs ≤ w) :
    Run I r s w (.atom (.copy i j)) m (Ram.set m i x) 16 := by
  subst x
  exact .atom ⟨hd,hj⟩ hw

theorem run_bin (op : Op) (hd : i < s) (hj : j < s) (hk : a < s)
    (h : op.eval (m j) (m a) = x) (hw : x.natAbs ≤ w) :
    Run I r s w (.atom (.bin i op j a)) m (Ram.set m i x) 16 := by
  subst x
  exact .atom ⟨hd, hj, hk⟩ hw

theorem run_load (hd : i < s) (hj : j < s) (ha : a < s)
    (hptr : m j = (a : ℤ)) (h : m a = x) (hw : x.natAbs ≤ w) :
    Run I r s w (.atom (.load i j)) m (Ram.set m i x) 16 := by
  have haddr : Instr.access s r m (.load i j) := by
    simp only [Instr.access, hptr, Int.toNat_natCast]
    exact ⟨hd, hj, by omega, ha⟩
  have he : Instr.value I m (.load i j) = x := by
    simp only [Instr.value, hptr, Int.toNat_natCast, h]
  rw [← he]
  exact .atom haddr (by rwa [he])

theorem run_store (hi : i < s) (hj : j < s) (ha : a < s)
    (hptr : m i = (a : ℤ)) (hv : m j = x) (hw : x.natAbs ≤ w) :
    Run I r s w (.atom (.store i j)) m (Ram.set m a x) 16 := by
  have haddr : Instr.access s r m (.store i j) := by
    simp only [Instr.access, hptr, Int.toNat_natCast]
    exact ⟨hi,hj, by omega,ha⟩
  have he : Instr.step (.store i j) I m = Ram.set m a x := by
    simp only [Instr.step, Instr.dest, Instr.value, hptr, Int.toNat_natCast, hv]
  rw [← he]
  exact .atom haddr (by change (m j).natAbs ≤ w; rwa [hv])

/-- All slots outside the half-open interval [lo,hi) are preserved. -/
def Fixed (lo hi : ℕ) (m n : Store) : Prop := ∀ i, i < lo ∨ hi ≤ i → n i = m i

theorem Fixed.refl (lo hi : ℕ) (m : Store) : Fixed lo hi m m := fun _ _ => rfl

theorem Fixed.trans (h : Fixed lo hi m n) (g : Fixed lo hi n z) : Fixed lo hi m z :=
  fun i hi => (g i hi).trans (h i hi)

theorem Fixed.weaken (h : Fixed lo hi m n) (hl : a ≤ lo) (hu : hi ≤ b) : Fixed a b m n :=
  fun i h' => h i (by omega)

theorem Fixed.update (m : Store) (x : ℤ) (hl : lo ≤ i) (hu : i < hi) :
    Fixed lo hi m (Ram.set m i x) := by
  intro k hk
  exact set_ne _ _ (by omega)

theorem Fixed.low (h : Fixed lo hi m n) (h' : i < lo) : n i = m i := h i (.inl h')
theorem Fixed.high (h : Fixed lo hi m n) (h' : hi ≤ i) : n i = m i := h i (.inr h')

/-- A contiguous region of high words may be overwritten in addition to
    the low scratch slots. -/
def Frame (lo addr N : ℕ) (m n : Store) : Prop :=
  ∀ i, i < lo ∨ 16 ≤ i → Outside i addr N → n i = m i

theorem Frame.trans (h : Frame lo a N m n) (g : Frame lo a N n z) : Frame lo a N m z :=
  fun i hi hx => (g i hi hx).trans (h i hi hx)

theorem Frame.low (h : Frame lo a N m n) (ha : lo ≤ a) (hi : i < lo) : n i = m i :=
  h i (.inl hi) (.inl (by omega))

theorem Frame.high (h : Frame lo a N m n) (hi : 16 ≤ i) (he : Outside i a N) :
    n i = m i := h i (.inr hi) he

theorem Frame.weaken (h : Frame lo a N m n) (hl : i ≤ lo) : Frame i a N m n :=
  fun k hk he => h k (by omega) he

theorem Fixed.frame (h : Fixed lo 16 m n) (a N : ℕ) : Frame lo a N m n :=
  fun i hi _ => h i hi

theorem Segment.capacity (h : Segment s a N) : 16 ≤ s := by unfold Segment at h; omega

theorem Segment.index (h : Segment s a N) (hi : i < N) : a+i < s := by
  unfold Segment at h; omega

theorem Segment.upper (h : Segment s a N) (i : ℕ) : 16 ≤ a+i := by
  unfold Segment at h; omega

theorem Separate.symm (h : Separate a b N) : Separate b a N := Or.symm h

theorem Separate.outside (h : Separate a b N) (hi : i < N) : Outside (a+i) b N := by
  unfold Separate at h; unfold Outside; omega

/-- Bound on all data words of one dense vector segment. -/
def Capped (m : Store) (a N V : ℕ) : Prop := ∀ i < N, (m (a+i)).natAbs ≤ V

theorem Capped.move {V : ℕ} (h : Capped m a N V) (he : ∀ i < N, n (a+i) = m (a+i)) :
    Capped n a N V := fun i hi => by rw [he i hi]; exact h i hi

theorem Placed.cap {d V : ℕ} {x : Vec R d} (hR : 0 < R)
    (h : Placed m a x) (hx : Bounded x V) : Capped m a (R^d) V := by
  intro i hi
  obtain ⟨j, rfl⟩ := offset_surjective hR hi
  rw [h j]
  exact hx j

theorem Placed.move {d : ℕ} {x : Vec R d}
    (h : Placed m a x) (he : ∀ i < R^d, n (a+i) = m (a+i)) : Placed n a x :=
  fun j => (he _ (offset_lt _)).trans (h j)

theorem Placed.bound {V d : ℕ} {x : Vec R d} (h : Placed m a x)
    (hc : Capped m a (R^d) V) : Bounded x V :=
  fun i => by rw [← h i]; exact hc _ (offset_lt _)

end Word3.Kron
