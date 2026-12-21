import Word3.ColumnGather

/-! Signed target digits are read from the original input tape. The last
    array starts at 4+4*n, after the length header and the four source arrays. -/
namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Carry

variable {x : Instance} {n κ w b d t p k a f : ℕ}

theorem read_target (hx : Admissible x n κ w) (j : Fin x.c) :
    4+4*n+j.val < inputWords n ∧ x.tape n (4+4*n+j.val) = x.C j := by
  have h := hx.lengthC
  constructor
  · unfold inputWords;omega
  · rw [show 4+4*n+j.val = 4*n+j.val+4 by omega,Instance.tape]
    simp [show ¬4*n+j.val<n by omega,show ¬4*n+j.val<2*n by omega,
      show ¬4*n+j.val<3*n by omega,show ¬4*n+j.val<4*n by omega,Instance.pad]

theorem pattern_digit (q : Pattern d) (i : ℕ) :
    (Numbering.patterns d q).val / 2^i % 2 = atPos q (i+1) := by
  rw [atPos]
  by_cases hi : i < d
  · rw [dite_eq_left hi]
    have h := Numbering.raw_digit finTwoEquiv.symm (Numbering.patterns d q) ⟨i,hi⟩
    unfold Numbering.patterns at h
    rw [Equiv.symm_apply_apply] at h
    have hbit (a : Bool) : (finTwoEquiv.symm a).val = a.toNat := by cases a <;> decide
    rw [hbit] at h
    exact h.symm
  · rw [dite_eq_right hi,Nat.div_eq_of_lt]
    · exact (Numbering.patterns d q).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))

theorem shift_target (hx : Admissible x n κ w) (j : Fin x.c) :
    (↑(shifted (2*n^κ) (x.C j)) : ℤ) = x.C j + ↑(2*n^κ : ℕ) ∧
      shifted (2*n^κ) (x.C j) ≤ 4*n^κ := by
  have h := hx.valuesC j
  exact ⟨shifted_eq (by omega), (shifted_bound (by omega : (x.C j).natAbs ≤ 2*n^κ)).trans
    (by omega)⟩

def targetDigit (b z : ℕ) (q : Pattern d) (i : ℕ) : ℤ :=
  ↑(digit b z i) + (b : ℤ)*atPos q (i+1) - atPos q i

def carryWord (q : Pattern d) := (Numbering.patterns d q).val

structure DigitsState (b z p i k : ℕ) (q : Pattern d) (m : Store) : Prop where
  one : m 17 = 1
  two : m 18 = 2
  radix : m 19 = (b : ℤ)
  ptr : m 23 = (p : ℤ)
  remaining : m 30 = (k : ℤ)
  target : m 31 = (↑(z / b^i : ℕ))
  mask : m 32 = (↑(carryWord q / 2^i : ℕ))
  last : m 33 = (atPos q i : ℕ)

variable {m I : Store} {q : Pattern d} {s l z i : ℕ}

theorem digit_step (hb : 2 ≤ b) (hs : p < s) (hlo : base ≤ p) (hw : s ≤ w)
    (hc : 2*b ≤ w) (hz : z ≤ w) (hq : carryWord q ≤ w) (hk : k ≤ w)
    (h : DigitsState b z p i (k+1) q m) :
    ∃ y, Run I l s w targetStep m y 188 ∧
      DigitsState b z (p+1) (i+1) k q y ∧ y p = targetDigit b z q i ∧
      Guard p (p+1) m y := by
  have hlow : 64 ≤ p := hlo
  have hbc : (b : ℤ) ≠ 0 := by omega
  have hprev := atPos_le q i
  have hnext := atPos_le q (i+1)
  have hprod := Nat.mul_le_mul_left b hnext
  rw [Nat.mul_one] at hprod
  have hdig := digit_lt (by omega : 0 < b) z i
  have hnorm : (targetDigit b z q i).natAbs ≤ w := by
    rw [targetDigit,←Int.natCast_mul]
    omega
  let y₁ := Ram.set m 34 (↑(atPos q (i+1)) : ℤ)
  let y₂ := Ram.set y₁ 35 (↑(digit b z i) : ℤ)
  let y₃ := Ram.set y₂ 36 (↑(b*atPos q (i+1) : ℕ))
  let y₄ := Ram.set y₃ 36 (↑(digit b z i+b*atPos q (i+1) : ℕ))
  let y₅ := Ram.set y₄ 36 (targetDigit b z q i)
  let y₆ := Ram.set y₅ p (targetDigit b z q i)
  let y₇ := Ram.set y₆ 23 (↑(p+1 : ℕ))
  let y₈ := Ram.set y₇ 31 (↑(z / b^(i+1) : ℕ))
  let y₉ := Ram.set y₈ 32 (↑(carryWord q / 2^(i+1) : ℕ))
  let y₁₀ := Ram.set y₉ 33 (↑(atPos q (i+1)) : ℤ)
  let y₁₁ := Ram.set y₁₀ 30 (k : ℤ)
  have r₁ : Run I l s w (.atom (.bin 34 .mod 32 18)) m y₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,h.mask,h.two,ite_eq_right (by decide : (2:ℤ) ≠ 0)]
          exact (Int.natCast_emod _ _).symm.trans (congrArg (Nat.cast : ℕ → ℤ) (pattern_digit q i)))
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I l s w (.atom (.bin 35 .mod 31 19)) y₁ y₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show y₁ 31 = _ from (set_ne _ _ (by decide : 31 ≠ 34)).trans h.target,
          show y₁ 19 = _ from (set_ne _ _ (by decide : 19 ≠ 34)).trans h.radix,ite_eq_right hbc]
          exact (Int.natCast_emod _ _).symm)
      (by rw [Int.natAbs_natCast]; omega)
  have r₃ : Run I l s w (.atom (.bin 36 .mul 19 34)) y₂ y₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [y₂,y₁,Ram.set,Op.eval,h.radix]) (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I l s w (.atom (.bin 36 .add 35 36)) y₃ y₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [y₃,y₂,Ram.set,Op.eval]) (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I l s w (.atom (.bin 36 .sub 36 33)) y₄ y₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [y₄,y₃,y₂,y₁,Ram.set,Op.eval,targetDigit,h.last]) hnorm
  have hf₅ (j : ℕ) (hj : j < 34) : y₅ j = m j :=
    (set_ne _ _ (by omega : j ≠ 36)).trans ((set_ne _ _ (by omega : j ≠ 36)).trans
      ((set_ne _ _ (by omega : j ≠ 36)).trans ((set_ne _ _ (by omega : j ≠ 35)).trans
        (set_ne _ _ (by omega : j ≠ 34)))))
  have r₆ : Run I l s w (.atom (.store 23 36)) y₅ y₆ 16 :=
    run_store (by omega) (by omega) hs ((hf₅ _ (by decide)).trans h.ptr)
      (set_same _ _ _) hnorm
  have hf₆ (j : ℕ) (hj : j < 34) : y₆ j = m j :=
    (set_ne _ _ (by omega : j ≠ p)).trans (hf₅ _ hj)
  have r₇ : Run I l s w (.atom (.bin 23 .add 23 17)) y₆ y₇ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hf₆ _ (by decide),hf₆ _ (by decide),h.ptr,h.one];omega)
      (by rw [Int.natAbs_natCast];omega)
  have hf₇ (j : ℕ) (hj : j < 34) (hne : j ≠ 23) : y₇ j = m j :=
    (set_ne _ _ hne).trans (hf₆ _ hj)
  have r₈ : Run I l s w (.atom (.bin 31 .div 31 19)) y₇ y₈ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hf₇ _ (by decide) (by decide),hf₇ _ (by decide) (by decide),
          h.target,h.radix,ite_eq_right hbc,←Int.natCast_ediv,Nat.div_div_eq_div_mul,←Nat.pow_succ])
      (by rw [Int.natAbs_natCast]; exact (Nat.div_le_self _ _).trans hz)
  have r₉ : Run I l s w (.atom (.bin 32 .div 32 18)) y₈ y₉ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show y₈ 32 = _ from (set_ne _ _ (by decide : 32 ≠ 31)).trans
            ((hf₇ _ (by decide) (by decide)).trans h.mask),
          show y₈ 18 = _ from (set_ne _ _ (by decide : 18 ≠ 31)).trans
            ((hf₇ _ (by decide) (by decide)).trans h.two),
          ite_eq_right (by decide : (2:ℤ) ≠ 0)]
          rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,Int.natCast_ediv _ 2]; rfl)
      (by rw [Int.natAbs_natCast]; exact (Nat.div_le_self _ _).trans hq)
  have hv₆ : y₆ 34 = (atPos q (i+1) : ℕ) := by
    rw [show y₆ 34 = y₅ 34 from set_ne _ _ (by omega)]
    simp [y₅,y₄,y₃,y₂,y₁,Ram.set]
  have r₁₀ : Run I l s w (.atom (.copy 33 34)) y₉ y₁₀ 16 :=
    run_copy (by omega) (by omega) (by simp [y₉,y₈,y₇,Ram.set,hv₆])
      (by rw [Int.natAbs_natCast]; omega)
  have r₁₁ : Run I l s w (.atom (.bin 30 .sub 30 17)) y₁₀ y₁₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [y₁₀,y₉,y₈,y₇,Ram.set,Op.eval,hf₆ 30 (by decide),hf₆ 17 (by decide),h.remaining,h.one])
      (by rwa [Int.natAbs_natCast])
  have hg : Guard p (p+1) m y₁₁ := by
    intro j hj
    have hrow : j < 22 ∨ j = 25 ∨ j = 28 ∨ j = 29 ∨ (64 ≤ j ∧ j ≠ p) := by
      unfold stable base at hj;omega
    simp only [y₁₁,y₁₀,y₉,y₈,y₇,y₆,y₅,y₄,y₃,y₂,y₁, Ram.set,
      show j ≠ 30 by omega,show j ≠ 33 by omega,show j ≠ 32 by omega,
      show j ≠ 31 by omega,show j ≠ 23 by omega,show j ≠ p by omega,
      show j ≠ 36 by omega,show j ≠ 35 by omega,show j ≠ 34 by omega,↓reduceIte]
  refine ⟨y₁₁,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ (.seq r₆ (.seq r₇ (.seq r₈
    (.seq r₉ (.seq r₁₀ (.seq r₁₁ .skip)))))))))),
    ⟨(hg.stable (.inl (by decide))).trans h.one,(hg.stable (.inl (by decide))).trans h.two,
      (hg.stable (.inl (by decide))).trans h.radix,?_,?_,?_,?_,?_⟩,?_,hg⟩
  · simp [y₁₁,y₁₀,y₉,y₈,y₇,Ram.set]
  · exact set_same _ _ _
  · simp [y₁₁,y₁₀,y₉,y₈,Ram.set]
  · simp [y₁₁,y₁₀,y₉,Ram.set]
  · simp [y₁₁,y₁₀,Ram.set]
  · exact (set_ne _ _ (by omega : p ≠ 30)).trans ((set_ne _ _ (by omega : p ≠ 33)).trans
      ((set_ne _ _ (by omega : p ≠ 32)).trans ((set_ne _ _ (by omega : p ≠ 31)).trans
        ((set_ne _ _ (by omega : p ≠ 23)).trans (set_same _ _ _)))))

end Word3.Columns
