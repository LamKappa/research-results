import DD.Layers
namespace DD.Price
noncomputable section

def triplePay (M S : ℝ) := (4/3)*Δ M + 9/100*θ M + 1/100*(1-θ M)*S
def tripleCore (S : ℝ) := (2165/10000)*S + (284/10000)*S^2

theorem triple_prune {M x y : ℝ} (x0 : 0 ≤ x) (le : x ≤ y) :
    triplePay M y - tripleCore y ≤ triplePay M x - tripleCore x := by
  unfold triplePay tripleCore
  have p := (θ_bounds M).1
  nlinarith only [p, le,x0,mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ y+x by linarith),
    mul_nonneg (sub_nonneg.mpr le) p]

theorem late_triple {m S M : ℝ} (l : 69/50 ≤ M) (hm : 1 ≤ m) (r : m ≤ 3)
    (sub : m ≤ M) (sum : 3-m+max 0 (2-m) ≤ S) :
    triplePay M S ≤ tripleCore S - F m + F 3 := by
  have t := θ_bounds M
  rcases le_total 2 m with hi|lo
  · rw [max_eq_left (sub_nonpos.mpr hi),add_zero] at sum
    have h := triple_prune (M:=M) (sub_nonneg.mpr r) sum
    have z : F m - F 3 ≤ (15358/100000)*(3-m) := by
      have p := F_chord (by norm_num) hi r
      have e := mul_le_mul_of_nonneg_right F2to3.le (sub_nonneg.mpr r)
      linarith only [p,e]
    have v := θ_mono (by linarith : 0 < m) sub
    have w : triplePay M (3-m) ≤ tripleCore (3-m) - (15358/100000)*(3-m) := by
      rw [triplePay,Δ_empty (hi.trans sub),tripleCore]
      rcases le_total (5/2) m with b|b
      · have le := v.trans (θ_back b r)
        have pos : 0 ≤ 9/100 - (3-m)/100 := by linarith
        linarith only [mul_le_mul_of_nonneg_right le pos,sq_nonneg (3-m),r]
      · have le := v.trans (θ_front hi b)
        have pos : 0 ≤ 9/100 - (3-m)/100 := by linarith
        linarith only [mul_le_mul_of_nonneg_right le pos, sq_nonneg (m-2),hi]
    linarith only [h,z,w]
  · have le : 1+2*(2-m) ≤ S := by
      rw [max_eq_right (sub_nonneg.mpr lo)] at sum
      linarith
    have h := triple_prune (M:=M) (by linarith : 0 ≤ 1+2*(2-m)) le
    have z : F m - F 3 ≤ 15358/100000+(343/1000)*(2-m) := by
      have p := F_chord (by norm_num) hm lo
      have e := mul_le_mul_of_nonneg_right F1to2.le (sub_nonneg.mpr lo)
      linarith only [p,e,F2to3]
    have d : Δ M ≤ 8/100*(2-m) := by
      refine (Δ_bound l).trans ?_
      exact mul_le_mul_of_nonneg_left (max_le (sub_nonneg.mpr lo)
        (sub_le_sub_left sub _)) (by norm_num)
    have k : triplePay M (1+2*(2-m)) ≤ 4/3*(8/100*(2-m))+9/100 := by
      unfold triplePay
      have p : 0 ≤ 9/100-(1+2*(2-m))/100 := by linarith
      linarith only [d,mul_le_mul_of_nonneg_right t.2 p]
    unfold tripleCore at h ⊢
    linarith only [h,z,k,sq_nonneg (2-m),lo]

theorem pair_taylor {a : ℝ} (l : 0 ≤ a) (r : a ≤ 1) :
    2165/10000*a + 852/10000*a^2 ≤ F (2-a) - F 2 := by
  have w := F_left (by linarith : 0 < 2-a) (by linarith : 2-a ≤ 2)
  rw [show (2:ℝ)-(2-a)=a by ring] at w
  linarith only [w,mul_le_mul_of_nonneg_left G2.1.le l,mul_le_mul_of_nonneg_left J2.le (sq_nonneg a)]

theorem triple_lower {a b c : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    tripleCore (a+b+c) ≤ F (2-a) + F (2-b) + F (2-c) - 3*F 2 := by
  unfold tripleCore
  linarith only [pair_taylor ha.1 ha.2,pair_taylor hb.1 hb.2,pair_taylor hc.1 hc.2,
    sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
end
end DD.Price
