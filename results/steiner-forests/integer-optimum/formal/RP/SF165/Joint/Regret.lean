import RP.SF165.Joint.Potential
namespace R65.Smooth
noncomputable section
open R67 R67.Closure Finset
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] [QCode X]
  {a : X → X → Prop} {y w v f : X → ℚ} {A B : Finset X} {i j k : ℕ}

def cost (a : X → X → Prop) (y w v : X → ℚ) :=
  ∑ x,y x * v x * scan a y w x

theorem dot {r s b h : ℚ} (h₁ : r ≤ s + b) (h₂ : s ≤ r + b)
    (h₃ : 0 ≤ b) (h₄ : -10 ≤ h) (h₅ : h ≤ 10) : h*r ≤ h*s + 10*b := by
  rcases le_total 0 h with h'|h'
  · linarith only [mul_le_mul_of_nonneg_left h₁ h',mul_le_mul_of_nonneg_right h₅ h₃]
  · linarith only [mul_le_mul_of_nonpos_left h₂ h',mul_le_mul_of_nonneg_right h₄ h₃]

theorem drift (a : X → X → Prop) (hy : ∀ x,0 ≤ y x)
    (hv : ∀ x, -10 ≤ v x ∧ v x ≤ 10) (w : X → ℚ) :
    phi a y (fun x => w x + v x) ≤
      phi a y w + cost a y w v + 10 / breadth * total y := by
  refine (progress a y v w).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  unfold total cost
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h₁ : ∀ t,w t + v t ≤ w t + 10 := fun t => add_le_add le_rfl (hv t).2
  have h₂ : ∀ t,w t ≤ w t + v t + 10 := fun t => by linarith only [(hv t).1]
  have hs := dot (stable (a:=a) hy h₁ x) (stable (a:=a) hy h₂ x)
    (by positivity) (hv x).1 (hv x).2
  rw [mul_assoc (y x) (v x)]
  exact (mul_le_mul_of_nonneg_left hs (hy x)).trans_eq (by ring)

variable {n : ℕ} {u : ℕ → X → ℚ} {W : ℕ → X → ℚ}
structure Path (W u : ℕ → X → ℚ) : Prop where
  zero : W 0 = fun _ => 0
  move : ∀ j, W (j+1) = fun x => W j x + u j x
  bound : ∀ j x, -10 ≤ u j x ∧ u j x ≤ 10

omit [Fintype X] [DecidableEq X] [QCode X] in
theorem Path.record (h : Path W u) (A : Finset X) (y : X → ℚ) (n : ℕ) :
    load y (W n) A = ∑ j ∈ range n, load y (u j) A := by
  induction n with
  | zero => simp [h.zero,load]
  | succ n ih =>
    rw [h.move,sum_range_succ,← ih]
    simp only [load,mul_add,sum_add_distrib]

theorem trace (a : X → X → Prop) (hy : ∀ x,0 ≤ y x) (h : Path W u) (n : ℕ) :
    phi a y (W n) ≤ (∑ j ∈ range n, cost a y (W j) (u j)) + n * (10 / breadth * total y) := by
  induction n with
  | zero =>
    rw [h.zero,sum_range_zero,Nat.cast_zero,zero_mul,zero_add]
    exact start _ hy
  | succ n ih =>
    rw [h.move,sum_range_succ,Nat.cast_succ]
    linarith only [ih,drift a hy (h.bound n) (W n)]

def penalty : ℚ := 10 / breadth + 10*breadth / length
theorem tiny : penalty ≤ 1/10^13 := by norm_num [penalty,breadth,length]

theorem regret (hy : ∀ x,0 ≤ y x) (h : Path W u) (hA : Closed a A) :
    avg length (fun j => load y (u j) A - cost a y (W j) (u j)) ≤ penalty * total y := by
  have hh := (behind (w:=W length) hy hA).trans (trace a hy h length)
  rw [h.record] at hh
  rw [avg,sum_sub_distrib,div_le_iff₀ length_pos,penalty]
  have he : 10*(breadth:ℚ)/(length:ℚ) * total y * length = 10*(breadth:ℚ) * total y := by
    rw [mul_right_comm,div_mul_cancel₀ _ length_pos.ne']
  linarith only [hh,he]

end
end R65.Smooth
