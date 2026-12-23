import StaticCore.Schur
namespace OnlineRTSP.Polytope
variable {I : Type}

theorem nonnegative_ratio {x y : Rat} (h : 0 ≤ x) (p : 0 < y) : 0 ≤ x/y := by
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.zero_mul];exact h

theorem scaled_quad (t : Rat) (l : List I) (A : Matrix I) (x : Vec I) :
    quad l A (scale t x)=t*t*quad l A x := by
  have e : mv l A (scale t x)=scale t (mv l A x) := funext (fun i => dot_scale l _ _ t)
  simp only [quad,form,e]
  rw [dot_scale,dot_swap,dot_scale,dot_swap]
  grind

theorem energy_step {p : Rat} (hp : 0 < p) (x u h : Rat) :
    2*x*h + 2*h/p*u ≤ (p*x*x+2*x*u+u*u/p)+h*h/p := by
  have e := nonnegative_ratio (psquare (p*x+u-h)) hp
  have d := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  simp only [Rat.div_def] at e ⊢
  have eq : (p*x+u-h)*(p*x+u-h)*p⁻¹ =
      p*x*x+2*x*u+u*u*p⁻¹+h*h*p⁻¹-2*x*h-2*h*p⁻¹*u := by grind
  rw [eq] at e
  exact (show ∀ a b c d : Rat, 0 ≤ a+b-c-d → c+d ≤ a+b by intros;grind) _ _ _ _ e

theorem thick_psd {l : List I} {r : Rat} {A : Matrix I} (h : thick l r A) :
    PSD l A := fun z => Rat.le_trans (psquare _) (h z)

variable [DecidableEq I] {l : List I} {r : Rat} {A : Matrix I}

theorem dual_lower (nd : l.Nodup) (pr : 0 < r) (sym : symmetric A)
    (big : thick l r A) (h z : Vec I) :
    2*dot l z h ≤ quad l A z+energy l A h := by
  induction l generalizing A h with
  | nil => change (2:Rat)*0 ≤ 0+0;grind
  | cons i l ih =>
    have hp := (pos_pivot nd (.head _) pr big).2
    have t := ih (List.nodup_cons.mp nd).2 (symmetric_adjust sym _ _ _)
      (thick_tail nd pr sym big) (rest i A h)
    have d : dot l z (rest i A h) = dot l z h - h i/A i i*dot l z (A i) := by
      rw [rest,dot_diff,dot_scale]
    rw [d] at t
    have e := energy_step hp (z i) (dot l z (A i)) (h i)
    rw [dot_cons,schur_value sym,energy]
    simp only [schur,Rat.div_def] at t e ⊢
    grind

theorem dual_cauchy (nd : l.Nodup) (pr : 0 < r) (sym : symmetric A)
    (big : thick l r A) (h z : Vec I) :
    dot l z h * dot l z h ≤ energy l A h * quad l A z := by
  apply discriminate (thick_psd big z)
  intro t
  have d := dual_lower nd pr sym big h (scale (-t) z)
  rw [scaled_quad,dot_swap,dot_scale,dot_swap] at d
  grind

theorem determinant_min (nd : l.Nodup) (pr : 0 < r) (sym : symmetric A)
    (big : thick l r A) : (r*r)^l.length ≤ det l A := by
  induction l generalizing A with
  | nil => rw [det,List.length_nil,Rat.pow_zero];exact Rat.le_refl
  | cons i l ih =>
    have low := ih (List.nodup_cons.mp nd).2 (symmetric_adjust sym _ _ _)
      (thick_tail nd pr sym big)
    rw [det,List.length_cons,Rat.pow_succ,Rat.mul_comm _ (r*r)]
    exact px (psquare r) (pos_pivot nd (.head _) pr big).1
      (Rat.pow_nonneg (psquare r)) low

theorem det_positive (nd : l.Nodup) (pr : 0 < r) (sym : symmetric A)
    (big : thick l r A) : 0 < det l A := by
  have c := Rat.pow_pos (n:=l.length) (Rat.mul_pos pr pr)
  have t := determinant_min nd pr sym big
  grind

end OnlineRTSP.Polytope
