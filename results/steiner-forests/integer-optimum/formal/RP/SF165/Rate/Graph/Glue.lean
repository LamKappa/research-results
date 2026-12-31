import RP.SF165.Rate.Graph.Law

namespace R65.Rate.Graph.Law
open R67 Finset
noncomputable section
open scoped Classical
variable {X Y I : Type} [DecidableEq I] (p : Law X) (q : Law Y)
    (f : X → I) (g : Y → I)

def bucket (i : I) := p.avg (fun x => if f x=i then 1 else 0)

theorem bucket_pos {i : p.Ω} (hi : 0 < p.mass.w i) : 0 < p.bucket f (f (p.out i)) := by
  apply sum_pos'
  · intro j _
    dsimp only
    split
    · exact mul_nonneg (p.mass.nn _) zero_le_one
    simp
  exact ⟨i,mem_univ _,by simpa using hi⟩

def coupling (i : p.Ω) (j : q.Ω) :=
  if f (p.out i) = g (q.out j) then
    p.mass.w i * q.mass.w j / p.bucket f (f (p.out i)) else 0

theorem coupling_swap (h : p.bucket f = q.bucket g) (i : p.Ω) (j : q.Ω) :
    p.coupling q f g i j = q.coupling p g f j i := by
  unfold coupling
  by_cases e : f (p.out i) = g (q.out j)
  · rw [ite_eq_left e,ite_eq_left e.symm,h,e,mul_comm]
  rw [ite_eq_right e,ite_eq_right (Ne.symm e)]

theorem coupling_rows (h : p.bucket f = q.bucket g) (i : p.Ω) :
    ∑ j, p.coupling q f g i j = p.mass.w i := by
  rcases (p.mass.nn i).eq_or_lt with he|he
  · simp [coupling,← he]
  have hp := p.bucket_pos f he
  let u := f (p.out i)
  calc
    _ = p.mass.w i * q.bucket g u / p.bucket f u := by
      unfold bucket avg Mass.avg
      rw [mul_sum,div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro j _
      unfold coupling
      by_cases e : f (p.out i) = g (q.out j)
      · simp [e,u,div_eq_mul_inv,bucket,avg,Mass.avg]
      simp [u,e,Ne.symm e]
    _ = _ := by rw [← h,mul_div_cancel_right₀ _ hp.ne']

theorem coupling_cols (h : p.bucket f = q.bucket g) (j : q.Ω) :
    ∑ i, p.coupling q f g i j = q.mass.w j := by
  simp only [coupling_swap p q f g h]
  exact q.coupling_rows p g f h.symm j

theorem coupling_good {i : p.Ω} {j : q.Ω} (h : 0 < p.coupling q f g i j) :
    0 < p.mass.w i ∧ 0 < q.mass.w j ∧ f (p.out i) = g (q.out j) := by
  unfold coupling at h
  split at h
  next he =>
    refine ⟨(p.mass.nn i).lt_of_ne ?_,(q.mass.nn j).lt_of_ne ?_,he⟩
    · intro hz; simp [← hz] at h
    intro hz; simp [← hz] at h
  exact (lt_irrefl _ h).elim

def couple (h : p.bucket f = q.bucket g) : Law (X × Y) where
  Ω := p.Ω × q.Ω
  finite := inferInstance
  mass := {
    w := fun ij => p.coupling q f g ij.1 ij.2
    nn := by
      rintro ⟨i,j⟩
      rcases (p.mass.nn i).eq_or_lt with he|he
      · simp [coupling,← he]
      unfold coupling
      split
      · exact div_nonneg (mul_nonneg he.le (q.mass.nn j)) (p.bucket_pos f he).le
      exact le_rfl
    total := by rw [Fintype.sum_prod_type]; simp only [coupling_rows p q f g h,p.mass.total] }
  out := fun ij => (p.out ij.1,q.out ij.2)

theorem couple_fst (h : p.bucket f = q.bucket g) (v : X → ℚ) :
    (p.couple q f g h).avg (fun x => v x.1) = p.avg v := by
  change (∑ ij : p.Ω × q.Ω, p.coupling q f g ij.1 ij.2 * v (p.out ij.1)) = _
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul,coupling_rows p q f g h,avg,Mass.avg]

theorem couple_snd (h : p.bucket f = q.bucket g) (v : Y → ℚ) :
    (p.couple q f g h).avg (fun x => v x.2) = q.avg v := by
  change (∑ ij : p.Ω × q.Ω, p.coupling q f g ij.1 ij.2 * v (q.out ij.2)) = _
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [← sum_mul,coupling_cols p q f g h,avg,Mass.avg]

end
end R65.Rate.Graph.Law
