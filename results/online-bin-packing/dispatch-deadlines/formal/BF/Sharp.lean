import BF.Recursive
import BF.Upper
import OBP

namespace OBP.BF

theorem example_counts (j : ℕ) :
    ∃ xs : List Item, Valid xs ∧ opt xs + 1 = 10*4^j+2*j ∧
      ∀ A, IsBF A → cost A xs + 11 = 27*4^j := by
  obtain ⟨_,T,K,_,he,hu,ht,hk,job,tr⟩ := patterns j
  obtain ⟨xs,hv,ho,hc⟩ := realize job tr he hu
  exact ⟨xs,hv,by omega,fun A act => by rw [hc A act]; omega⟩

private theorem growth (j : ℕ) : ((j:ℝ)+1)^2 ≤ (4:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ (4:ℝ) j]
    have hj := Nat.cast_nonneg (α:=ℝ) j
    linarith [sq_nonneg (j:ℝ)]

theorem lower : Lower := by
  intro r C m hr
  have pos : 0 < 27-10*r := by linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (max (m:ℝ) ((3*|r|+|C|+12)/(27-10*r)))
  obtain ⟨ma,lo⟩ := max_lt_iff.mp hj
  have mj : m < j := by exact_mod_cast ma
  have large := (div_lt_iff₀ pos).mp lo
  have j0 := Nat.cast_nonneg (α:=ℝ) j
  have lb : (3*|r|+|C|+12)*((j:ℝ)+1) < 4^j*(27-10*r) := by
    have lo' := mul_lt_mul_of_pos_right large (show 0 < (j:ℝ)+1 by positivity)
    have high := mul_le_mul_of_nonneg_right (growth j) pos.le
    linarith only [lo',high,mul_pos (show (0:ℝ)<j+1 by positivity) pos]
  obtain ⟨xs,hv,ho,hc⟩ := example_counts j
  refine ⟨xs,hv,by omega,?_⟩
  intro A ha
  have e : (opt xs:ℝ)+1 = 10*4^j+2*(j:ℝ) := by exact_mod_cast ho
  have c : (cost A xs:ℝ)+11 = 27*4^j := by exact_mod_cast hc A ha
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self r) j0
  have h2 := mul_nonneg (abs_nonneg r) j0
  have h3 := mul_nonneg (abs_nonneg C) j0
  linarith only [lb,congrArg (fun z : ℝ => r*z) e,c,h1,h2,h3,
    abs_nonneg r,neg_le_abs r,le_abs_self C,j0]

theorem exists_bf : ∃ A, IsBF A :=
  ⟨_,EF.obeys_make EF.Batch.bf_possible⟩

theorem exact_BF {A : Online} (act : IsBF A) (r : ℝ) :
    (Guarantee A r 0 ↔ 27/10 ≤ r) ∧ ((∃ C, Guarantee A r C) ↔ 27/10 ≤ r) := by
  have nec {C} (g : Guarantee A r C) : 27/10 ≤ r := by
    by_contra! h
    obtain ⟨xs,hv,_,ex⟩ := lower r C 0 h
    exact (ex A act).not_ge (g xs hv)
  have suff (h : 27/10 ≤ r) : Guarantee A r 0 := by
    intro xs hv
    linarith only [upper A act xs hv,
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (opt xs))]
  exact ⟨⟨nec,suff⟩,⟨fun ⟨_,h⟩ => nec h,fun h => ⟨0,suff h⟩⟩⟩

end OBP.BF
