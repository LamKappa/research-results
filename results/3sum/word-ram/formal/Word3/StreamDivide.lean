import Word3.StreamPower

/-! Divide the written compact results in place. Inputs, all descriptors,
    and unrelated memory outside the low scratch bank are preserved. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l k t A B D d e Y length p : ℕ}

def divideStep : Code :=
  line [.bin 9 .sub 9 5, .bin 14 .add 92 9, .load 15 14,
    .bin 15 .div 15 10, .store 14 15]

def divide (A B Y : ℕ) :=
  Code.seq (denominator A B Y) (.loop 9 divideStep)

theorem divide_step (hs : p+(k+1) ≤ s) (hp : 97 ≤ p) (hsw : s ≤ w)
    (hpos : 0 < D) (ha : m 92 = (p : ℤ)) (hd : m 10 = (D : ℤ))
    (hc : m 9 = (↑(k+1 : ℕ))) (h1 : m 5 = 1) (hword : (m (p+k)).natAbs ≤ w) :
    ∃ n, Run I l s w divideStep m n 86 ∧ n 9 = (k : ℤ) ∧
      n (p+k) = m (p+k) / (D : ℤ) ∧
      ∀ i, i ≠ 9 → i ≠ 14 → i ≠ 15 → i ≠ p+k → n i = m i := by
  let x₁ := Ram.set m 9 (k : ℤ)
  let x₂ := Ram.set x₁ 14 (↑(p+k : ℕ))
  let x₃ := Ram.set x₂ 15 (m (p+k))
  let x₄ := Ram.set x₃ 15 (m (p+k)/(D : ℤ))
  let x₅ := Ram.set x₄ (p+k) (m (p+k)/(D : ℤ))
  have hquot := (Int.natAbs_ediv_le_natAbs (m (p+k)) (D : ℤ)).trans hword
  have r₁ : Run I l s w (.atom (.bin 9 .sub 9 5)) m x₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hc, h1]; omega) (by rw [Int.natAbs_natCast]; omega)
  have r₂ : Run I l s w (.atom (.bin 14 .add 92 9)) x₁ x₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₁,Ram.set,Op.eval,ha]) (by rw [Int.natAbs_natCast]; omega)
  have r₃ : Run I l s w (.atom (.load 15 14)) x₂ x₃ 16 :=
    run_load (by omega) (by omega) (by omega : p+k<s) (set_same _ _ _)
      ((set_ne _ _ (by omega : p+k ≠ 14)).trans (set_ne _ _ (by omega : p+k ≠ 9))) hword
  have r₄ : Run I l s w (.atom (.bin 15 .div 15 10)) x₃ x₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [x₃,x₂,x₁,Ram.set,Op.eval,hd,hpos.ne']) hquot
  have r₅ : Run I l s w (.atom (.store 14 15)) x₄ x₅ 16 :=
    run_store (by omega) (by omega) (by omega : p+k<s)
      (by simp [x₄,x₃,x₂,Ram.set]) (set_same _ _ _) hquot
  refine ⟨x₅,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ .skip)))), ?_, set_same _ _ _, ?_⟩
  · rw [show x₅ 9 = x₄ 9 from set_ne _ _ (by omega)]
    simp [x₄,x₃,x₂,x₁,Ram.set]
  · exact fun i h₁ h₂ h₃ h₄ => (set_ne _ _ h₄).trans ((set_ne _ _ h₃).trans
      ((set_ne _ _ h₃).trans ((set_ne _ _ h₂).trans (set_ne _ _ h₁))))

theorem divide_loop (hs : p+k ≤ s) (hp : 97 ≤ p) (hsw : s ≤ w)
    (hpos : 0 < D) (ha : m 92 = (p : ℤ)) (hd : m 10 = (D : ℤ))
    (hc : m 9 = (k : ℤ)) (h1 : m 5 = 1) (hfit : Fits w m) :
    ∃ n, Run I l s w (.loop 9 divideStep) m n (90*k+3) ∧
      (∀ i < k, n (p+i) = m (p+i)/(D : ℤ)) ∧ Frame 4 p k m n := by
  induction k generalizing m with
  | zero => exact ⟨m,.stop (by omega) hc, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨x,r₁,hx,hv,hf⟩ := divide_step (I := I) (l := l)
      hs hp hsw hpos ha hd hc h1 (hfit _)
    obtain ⟨n,r₂,hn,hg⟩ := ih (by omega)
      ((hf _ (by omega) (by omega) (by omega) (by omega)).trans ha)
      ((hf _ (by omega) (by omega) (by omega) (by omega)).trans hd) hx
      ((hf _ (by omega) (by omega) (by omega) (by omega)).trans h1) (r₁.safe hfit)
    rw [show 90*(k+1)+3=86+(90*k+3)+4 by omega]
    refine ⟨n,.next (by omega) (by omega) r₁ r₂,?_,?_⟩
    · intro i hi
      by_cases he : i = k
      · subst i; exact (hg.high (by omega) (.inr le_rfl)).trans hv
      · rw [hn i (by omega), hf _ (by omega) (by omega) (by omega) (by omega)]
    · intro i hi ho
      unfold Outside at ho
      exact (hg i hi (by unfold Outside; omega)).trans
        (hf _ (by omega) (by omega) (by omega) (by omega))

theorem divide_run (hs : p+length*Y^e ≤ s) (hp : 97 ≤ p) (hsw : s ≤ w)
    (hA : 0 < A) (hB : 0 < B) (hY : 0 < Y)
    (h₁ : m 29 = (d : ℤ)) (h₂ : m 61 = (e : ℤ)) (h₃ : m 89 = (length : ℤ))
    (h₄ : m 92 = (p : ℤ)) (hfit : Fits w m)
    (ha : A ≤ w) (hb : B ≤ w) (hy : Y ≤ w) (hpow : Y^e ≤ w)
    (hh : scalar A B d e ≤ w) :
    ∃ n, Run I l s w (divide A B Y) m n (312+39*d+78*e+90*(length*Y^e)) ∧
      (∀ i < length*Y^e, n (p+i) = m (p+i)/(scalar A B d e : ℤ)) ∧
      Frame 4 p (length*Y^e) m n := by
  have hd := hfit 29
  have he := hfit 61
  rw [h₁, Int.natAbs_natCast] at hd
  rw [h₂, Int.natAbs_natCast] at he
  obtain ⟨x,hr,hsize,hD,h1,hf⟩ := denominator_run (I := I) (l := l)
    (s := s) (by omega) hA hB hY h₁ h₂ h₃ hd he ha hb hy hpow hh (by omega)
  have hpos : 0 < scalar A B d e := Nat.mul_pos (Nat.pow_pos hA) (Nat.pow_pos hB)
  obtain ⟨n,ht,hvalue,hg⟩ := divide_loop (I := I) (l := l) hs hp hsw hpos
    ((hf.high (by decide : 13 ≤ 92)).trans h₄) hD hsize h1 (hr.safe hfit)
  have hrun := Run.seq hr ht
  rw [show 312+39*d+78*e+90*(length*Y^e) =
    (308+39*d+78*e)+(90*(length*Y^e)+3)+1 by omega]
  exact ⟨n,hrun,fun i hi => by rw [hvalue _ hi,hf.high (by omega : 13 ≤ p+i)],
    ((hf.weaken le_rfl (by decide : 13 ≤ 16)).frame _ _).trans hg⟩

end Word3.Stream
