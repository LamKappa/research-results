import Word3.ColumnCode

namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Zero Word3.Zero.Low

variable {I m n z : Store} {s w r D K count col out p q t i k u j a b : ℕ}

theorem stable_low (h : stable i) : i < base := by unfold stable base at *; omega

theorem Guard.refl (m : Store) (p q : ℕ) : Guard p q m m := fun _ _ => rfl

theorem Guard.next (h : Guard p q m n) (g : Guard q t n z) (hp : p ≤ q) (ht : q ≤ t) :
    Guard p t m z := by
  intro i hi
  rcases hi with hi | hi
  · exact (g _ (.inl hi)).trans (h i (.inl hi))
  · exact (g _ (.inr (by omega))).trans (h i (.inr (by omega)))

theorem Guard.high (h : Guard p q m n) (hi : base ≤ i) (hj : q ≤ i) : n i = m i :=
  h _ (.inr ⟨hi,.inr hj⟩)

theorem Guard.stable (h : Guard p q m n) (hi : Columns.stable i) : n i = m i :=
  h _ (.inl hi)

theorem Guard.fixed (h : Guard p q m n) : Prefix m n := by
  intro i hi
  exact h.stable (by unfold Columns.stable; omega)

theorem Prefix.trans (h : Prefix m n) (g : Prefix n z) : Prefix m z :=
  fun i hi => (g i hi).trans (h i hi)

theorem Prefix.header {d h carry : ℕ} (g : Prefix m n) (head : Header d h col out carry m) :
    Header d h col out carry n := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := head
  exact ⟨(g _ (by decide)).trans h₁,(g _ (by decide)).trans h₂,
    (g _ (by decide)).trans h₃,(g _ (by decide)).trans h₄,(g _ (by decide)).trans h₅⟩

theorem Params.move {H carry off N : ℕ} (h : Params D b H count col out carry off N m)
    (hzero : n 0 = (base : ℤ)) (hf : Prefix m n) :
    Params D b H count col out carry off N n :=
  ⟨hzero,(hf _ (by decide)).trans h.high,(hf _ (by decide)).trans h.source,
   (hf _ (by decide)).trans h.result,(hf _ (by decide)).trans h.mask,
   (hf _ (by decide)).trans h.cells,(hf _ (by decide)).trans h.dim,
   (hf _ (by decide)).trans h.one,(hf _ (by decide)).trans h.two,
   (hf _ (by decide)).trans h.radix,(hf _ (by decide)).trans h.atoms,
   (hf _ (by decide)).trans h.zero,(hf _ (by decide)).trans h.shift,
   (hf _ (by decide)).trans h.input⟩

theorem base_lt (D K : ℕ) : base+2 ≤ startAt K ∧ startAt K + 2 ≤ targetAt D K ∧
    endAt D K = targetAt D K+D := by
  have h₁ := Emit.start_le 0 D K
  have h₂ := Emit.head_lt 0 K
  unfold Emit.head at h₂
  unfold startAt targetAt endAt Emit.footprint
  omega

theorem target_position (D K : ℕ) : targetAt D K = startAt K + Packet.words D K + 2 := by
  unfold targetAt startAt Emit.source Emit.start Packet.space
  omega

theorem Room.low (_h : Room s w D K count col out) : base+2 ≤ endAt D K := by
  have := base_lt D K
  omega

theorem Room.fits (h : Room s w D K count col out) : endAt D K ≤ s :=
  h.src.trans ((Nat.le_add_right _ _).trans h.input)

theorem Room.low_s (h : Room s w D K count col out) : 66 ≤ s :=
  (h.low).trans h.fits

theorem Room.target (h : Room s w D K count col out) : targetAt D K + D ≤ s :=
  (base_lt _ _).2.2 ▸ h.fits

theorem Room.outside (h : Room s w D K count col out) {u j : ℕ}
    (hu : u < Packet.requestCount D K) (hj : j < count) :
    Outside (col+u*count+j) out (2*count) := by
  have ht := block_lt hu hj
  have hf := h.apart
  unfold Outside Stream.Far at *
  omega

/-- A contiguous interval of the column-major data seen from one row. -/
def Stripe (m : Store) (p count i : ℕ) (xs : List ℤ) :=
  ∀ j (hj : j < xs.length), m (p+j*count+i) = xs[j]

theorem Stripe.split {xs ys : List ℤ} (h : Stripe m p count i (xs ++ ys)) :
    Stripe m p count i xs ∧ Stripe m (p+xs.length*count) count i ys := by
  constructor
  · intro j hj
    rw [h _ (by simp; omega),List.getElem_append_left hj]
  · intro j hj
    have hz := h (xs.length+j) (by simp; omega)
    rw [List.getElem_append_right (by omega),Nat.add_mul,←Nat.add_assoc] at hz
    simpa only [Nat.add_sub_cancel_left] using hz

theorem Stripe.move {xs : List ℤ} (h : Stripe m p count i xs)
    (hf : ∀ j < xs.length, n (p+j*count+i) = m (p+j*count+i)) : Stripe n p count i xs :=
  fun j hj => (hf j hj).trans (h j hj)

theorem repeat_run (hacc : a < s) (hsrc : b < s) (hne : a ≠ b) (hm : m a = (u : ℤ))
    (hb : m b = (p : ℤ)) (hw : ∀ t ≤ k, u*p^t ≤ w) :
    ∃ n, Run I r s w (repeatMul a b k) m n (17*k+1) ∧
      n a = (↑(u*p^k : ℕ)) ∧ ∀ i, i ≠ a → n i = m i := by
  induction k generalizing m u with
  | zero => exact ⟨m,.skip,by simpa using hm,fun _ _ => rfl⟩
  | succ k ih =>
    let x := Ram.set m a (↑(u*p : ℕ))
    have h₁ : Run I r s w (.atom (.bin a .mul a b)) m x 16 :=
      run_bin _ hacc hacc hsrc (by rw [Op.eval,hm,hb,Int.natCast_mul])
        (by rw [Int.natAbs_natCast]; simpa using hw 1 (by omega))
    obtain ⟨n,h₂,hn,hf⟩ := ih (m := x) (u := u*p) (set_same _ _ _) ((set_ne _ _ hne.symm).trans hb)
      (fun t ht => by rw [Nat.mul_assoc,←Nat.pow_succ']; exact hw _ (by omega))
    rw [show 17*(k+1)+1 = 16+(17*k+1)+1 by omega,Nat.pow_succ',←Nat.mul_assoc]
    exact ⟨n,.seq h₁ h₂,hn,fun i hi => (hf i hi).trans (set_ne _ _ hi)⟩

end Word3.Columns
