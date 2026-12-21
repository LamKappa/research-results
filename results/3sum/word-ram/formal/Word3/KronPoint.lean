import Word3.KronScan

namespace Word3.Kron

open Word3.Ram

variable {I m : Store} {s w r N a b U V : ℕ}

theorem pointwise_run (ha : Segment s a N) (hb : Segment s b N) (hsep : Separate a b N)
    (hsw : s ≤ w) (ha' : m 1 = (a : ℤ)) (hb' : m 2 = (b : ℤ))
    (hn : m 4 = (N : ℤ)) (hone : m 5 = 1)
    (hA : Capped m a N U) (hB : Capped m b N V)
    (hu : U ≤ w) (hv : V ≤ w) (hm : U*V ≤ w) :
    ∃ n, Run I r s w pointwise m n (20+N*124) ∧
      (∀ i < N, n (a+i) = m (a+i) * m (b+i)) ∧ Frame 9 a N m n := by
  apply scan_run (body := pointItem) (t := 120) (f := fun i => m (a+i) * m (b+i))
    ha hb hsep hsw hn
  intro x i hi hl hc hxa hxb
  have hs := ha.capacity
  have hai := ha.index hi
  have hbi := hb.index hi
  have hla := ha.upper i
  have hlb := hb.upper i
  have hmul : (m (a+i)*m (b+i)).natAbs ≤ w := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (hA _ hi) (hB _ hi)).trans hm
  let x₁ := Ram.set x 9 (i : ℤ)
  let x₂ := Ram.set x₁ 14 (↑(a+i : ℕ))
  let x₃ := Ram.set x₂ 12 (m (a+i))
  let x₄ := Ram.set x₃ 15 (↑(b+i : ℕ))
  let x₅ := Ram.set x₄ 13 (m (b+i))
  let x₆ := Ram.set x₅ 12 (m (a+i) * m (b+i))
  let x₇ := Ram.set x₆ (a+i) (m (a+i) * m (b+i))
  have h₁ : Run I r s w (.atom (.bin 9 .sub 9 5)) x x₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hc, hl 5 (by decide), hone]; omega)
      (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run I r s w (.atom (.bin 14 .add 1 9)) x₁ x₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₁, Ram.set, Op.eval, hl 1 (by decide), ha'])
      (by rw [Int.natAbs_natCast]; omega)
  have h₃ : Run I r s w (.atom (.load 12 14)) x₂ x₃ 16 :=
    run_load (by omega) (by omega) hai (set_same _ _ _)
      ((set_ne _ _ (by omega : a+i ≠ 14)).trans ((set_ne _ _ (by omega : a+i ≠ 9)).trans hxa))
      ((hA _ hi).trans hu)
  have h₄ : Run I r s w (.atom (.bin 15 .add 2 9)) x₃ x₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₃, x₂, x₁, Ram.set, Op.eval, hl 2 (by decide), hb'])
      (by rw [Int.natAbs_natCast]; omega)
  have hf : Fixed 12 16 x₁ x₄ :=
    (Fixed.update _ _ (by decide : 12 ≤ 14) (by decide : 14 < 16)).trans
      ((Fixed.update _ _ (by decide : 12 ≤ 12) (by decide : 12 < 16)).trans
        (Fixed.update _ _ (by decide : 12 ≤ 15) (by decide : 15 < 16)))
  have h₅ : Run I r s w (.atom (.load 13 15)) x₄ x₅ 16 :=
    run_load (by omega) (by omega) hbi (set_same _ _ _)
      ((hf.high hlb).trans ((set_ne _ _ (by omega : b+i ≠ 9)).trans hxb)) ((hB _ hi).trans hv)
  have h₆ : Run I r s w (.atom (.bin 12 .mul 12 13)) x₅ x₆ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₅, x₄, x₃, Ram.set, Op.eval]) hmul
  have h₇ : Run I r s w (.atom (.store 14 12)) x₆ x₇ 16 :=
    run_store (by omega) (by omega) hai
      (by simp [x₆, x₅, x₄, x₃, x₂, Ram.set]) (set_same _ _ _) hmul
  have hg : Fixed 12 16 x₁ x₆ := hf.trans
    ((Fixed.update _ _ (by decide : 12 ≤ 13) (by decide : 13 < 16)).trans
      (Fixed.update _ _ (by decide : 12 ≤ 12) (by decide : 12 < 16)))
  refine ⟨x₇, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ (.seq h₆ (.seq h₇ .skip)))))),
    (set_ne _ _ (by omega : 9 ≠ a+i)).trans
      ((hg.low (by decide : 9 < 12)).trans (set_same _ _ _)), set_same _ _ _, ?_⟩
  intro j hj hne
  exact (set_ne _ _ hne).trans ((hg j (by omega)).trans (set_ne _ _ (by omega : j ≠ 9)))

end Word3.Kron
