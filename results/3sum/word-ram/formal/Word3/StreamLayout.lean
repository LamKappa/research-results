import Word3.StreamWindow

/-! Frequency-major compact slabs over one shared rank workspace. The
    two input slabs may alias, but neither overlaps the output slab. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a b c R d g p q z X Y F k N E : ℕ}
    {T : Spec a b c R}

def Far (a b n m : ℕ) := a+n ≤ b ∨ b+m ≤ a

structure Layout (s g p q z a b c R d F : ℕ) : Prop where
  rank : Buffer s g (3*R^d)
  left : Above s (boundary g R d) p (F*a^d)
  right : Above s (boundary g R d) q (F*b^d)
  result : Above s (boundary g R d) z (F*c^d)
  storeLeft : Far p z (F*a^d) (F*c^d)
  storeRight : Far q z (F*b^d) (F*c^d)

structure Header (R d F g p q z : ℕ) (m : Store) : Prop where
  ptr : Controls m d g (g+R^d) (g+2*R^d)
  freq : m 16 = (F : ℤ)
  left : m 17 = (p : ℤ)
  right : m 18 = (q : ℤ)
  out : m 19 = (z : ℤ)

structure Cursor (R d a b c F g p q z k : ℕ) (m : Store) : Prop extends Header R d F g p q z m where
  sizes : Sizes R a b c d m
  count : m 24 = (k : ℤ)

theorem Header.move (h : Header R d F g p q z m) (he : ∀ i < 20, Public i → n i = m i) :
    Header R d F g p q z n :=
  ⟨h.ptr.move (fun _ hi => he _ (by omega) (.inl hi)),
    (he _ (by decide) (.inr (.inl ⟨by decide,by decide⟩))).trans h.freq,
    (he _ (by decide) (.inr (.inl ⟨by decide,by decide⟩))).trans h.left,
    (he _ (by decide) (.inr (.inl ⟨by decide,by decide⟩))).trans h.right,
    (he _ (by decide) (.inr (.inl ⟨by decide,by decide⟩))).trans h.out⟩

theorem Sizes.move (h : Sizes R a b c d m) (he : ∀ i, Visible i → i < 24 ∨ i = 28 → n i = m i) :
    Sizes R a b c d n :=
  ⟨(he _ ⟨.inr (by decide), by decide⟩ (.inl (by decide))).trans h.big,
   (he _ ⟨.inr (by decide), by decide⟩ (.inl (by decide))).trans h.left,
   (he _ ⟨.inr (by decide), by decide⟩ (.inl (by decide))).trans h.right,
   (he _ ⟨.inr (by decide), by decide⟩ (.inl (by decide))).trans h.out,
   (he _ ⟨.inr (by decide), by decide⟩ (.inr rfl)).trans h.one⟩

theorem Cursor.move (h : Cursor R d a b c F g p q z k m) (he : ∀ i, Visible i → n i = m i) :
    Cursor R d a b c F g p q z k n := by
  refine ⟨h.toHeader.move ?_, h.sizes.move (fun i hi _ => he _ hi),
    (he 24 ⟨.inr (by decide),by decide⟩).trans h.count⟩
  intro i hi hj
  unfold Public at hj
  exact he _ ⟨by omega, by omega⟩

theorem Above.slice (hs : Above s E p (F*N)) (hk : k < F) :
    Above s E (p+k*N) N := by
  have h := Nat.mul_le_mul_right N hk
  rw [Nat.succ_mul] at h
  unfold Above at hs ⊢
  omega

theorem Layout.slice (hs : Layout s g p q z a b c R d F) (hk : k < F) :
    Window s g (p+k*a^d) (q+k*b^d) (z+k*c^d) a b c R d :=
  ⟨hs.rank, hs.left.slice hk, hs.right.slice hk, hs.result.slice hk⟩

theorem advance_run (hl : Layout s g p q z a b c R d F) (hsw : s ≤ w)
    (hF : F ≤ w) (hk : k < F) (hm : Cursor R d a b c F g p q z (k+1) m) :
    ∃ n, Run I l s w advance m n 120 ∧ Cursor R d a b c F g p q z k n ∧
      WindowRegs a b c R d g (p+k*a^d) (q+k*b^d) (z+k*c^d) n ∧ Protected m n := by
  have hs := hl.rank.visible
  have hp := (hl.slice hk).left.2
  have hq := (hl.slice hk).right.2
  have hz := (hl.slice hk).result.2
  let x₁ := Ram.set m 24 (k : ℤ)
  let x₂ := Ram.set x₁ 25 (↑(k*a^d : ℕ))
  let x₃ := Ram.set x₂ 25 (↑(p+k*a^d : ℕ))
  let x₄ := Ram.set x₃ 26 (↑(k*b^d : ℕ))
  let x₅ := Ram.set x₄ 26 (↑(q+k*b^d : ℕ))
  let x₆ := Ram.set x₅ 27 (↑(k*c^d : ℕ))
  let x₇ := Ram.set x₆ 27 (↑(z+k*c^d : ℕ))
  have h₁ : Run I l s w (.atom (.bin 24 .sub 24 28)) m x₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hm.count,hm.sizes.one]; omega) (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run I l s w (.atom (.bin 25 .mul 24 21)) x₁ x₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₁,Ram.set,Op.eval,hm.sizes.left]) (by rw [Int.natAbs_natCast]; omega)
  have h₃ : Run I l s w (.atom (.bin 25 .add 17 25)) x₂ x₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₂,x₁,Ram.set,Op.eval,hm.left]) (by rw [Int.natAbs_natCast]; omega)
  have h₄ : Run I l s w (.atom (.bin 26 .mul 24 22)) x₃ x₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₃,x₂,x₁,Ram.set,Op.eval,hm.sizes.right]) (by rw [Int.natAbs_natCast]; omega)
  have h₅ : Run I l s w (.atom (.bin 26 .add 18 26)) x₄ x₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₄,x₃,x₂,x₁,Ram.set,Op.eval,hm.right]) (by rw [Int.natAbs_natCast]; omega)
  have h₆ : Run I l s w (.atom (.bin 27 .mul 24 23)) x₅ x₆ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₅,x₄,x₃,x₂,x₁,Ram.set,Op.eval,hm.sizes.out]) (by rw [Int.natAbs_natCast]; omega)
  have h₇ : Run I l s w (.atom (.bin 27 .add 19 27)) x₆ x₇ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₆,x₅,x₄,x₃,x₂,x₁,Ram.set,Op.eval,hm.out]) (by rw [Int.natAbs_natCast]; omega)
  have hf : Fixed 24 28 m x₇ := by
    intro i hi
    exact (set_ne _ _ (by omega : i ≠ 27)).trans ((set_ne _ _ (by omega : i ≠ 27)).trans
      ((set_ne _ _ (by omega : i ≠ 26)).trans ((set_ne _ _ (by omega : i ≠ 26)).trans
        ((set_ne _ _ (by omega : i ≠ 25)).trans ((set_ne _ _ (by omega : i ≠ 25)).trans
          (set_ne _ _ (by omega : i ≠ 24)))))))
  have hh := hm.toHeader.move (n := x₇) (fun i hi _ => hf.low (by omega))
  have ht := hm.sizes.move (n := x₇) (fun i _ hi => hf i (by omega))
  refine ⟨x₇, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ (.seq h₆ (.seq h₇ .skip)))))),
    ⟨hh, ht, ?_⟩, ⟨hh.ptr, ht, ?_, ?_, ?_⟩, ?_⟩
  · simp [x₇,x₆,x₅,x₄,x₃,x₂,x₁,Ram.set]
  · simp [x₇,x₆,x₅,x₄,x₃,Ram.set]
  · simp [x₇,x₆,x₅,Ram.set]
  · exact set_same _ _ _
  · intro i hi
    unfold Public at hi
    exact hf _ (by omega)

end Word3.Stream
