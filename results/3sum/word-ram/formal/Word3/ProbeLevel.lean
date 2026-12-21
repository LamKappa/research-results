import Word3.ProbeSumBound

/-! Common finite exponents for all grouping passes and the data held by
one pair of directories. The operation units are the directory events,
including all empty probes and group lengths. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

variable [Fact p.Prime] {b : Fixed p (25*m)}
    {α : Type} [DecidableEq α] {v j : ℕ}

structure Bounded (L : Physical p m a α v) (z : ℕ) : Prop extends Lengths L z where
  x : Caps L.left L.x (bucket p z)
  y : Caps L.right L.y (bucket p z)
  c : Caps L.target L.z (bucket p z)

def levelWork (b : Fixed p (25*m)) (L : Physical p m a α v) (hj : j ≤ bitsPer p m a) (full : Bool) :=
  totalWork b (candidate b a) L (rightAt p m a) (leftAt p m a v) hj full

def countSchedule (b : Fixed p (25*m)) (L : Physical p m a α v) :=
  ∑ j : Level p (directRows p m a), levelWork b L (Nat.le_of_lt_succ j.isLt) false

omit [Fact p.Prime] in
private theorem real_add {x y : ℝ} {n : ℕ} (h : Grid p m a z) (hx : x ≤ (z:ℝ)^n)
    (hy : y ≤ (z:ℝ)^n) : x+y ≤ (z:ℝ)^(n+1) := by
  refine (add_le_add hx hy).trans ?_
  rw [←two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.large) (by positivity)

theorem level_count_bound (h : Grid p m a z) (hb : Ready b)
    (L : Physical p m a α v) (hl : Bounded L z)
    (hv : v ≤ tailRows p m a) (hj : j ≤ bitsPer p m a) :
    levelWork b L hj false ≤ z^29369405 := by
  have he := count_selected b (candidate b a) L (rightAt p m a) (leftAt p m a v)
    hj hl.y hl.c (candidate_ok b a)
  rw [Fintype.card_fin] at he
  have h1 : 2^j * Fintype.card (copiesOf b a) * emptyWork L ≤ z^29369400 :=
    relax h.pos (times (times ((Nat.pow_le_pow_right (by decide) hj).trans h.ell_pow)
      (pass_grid h hb)) (h.empty L hl.toLengths)) (by decide)
  have h2 := cast_bound h1
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h2
  have h3 := real_add h h2 (forward_cost h hb hl.left)
  have h4 := real_add h h3 ((inverse_cost h hb).trans
    (pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_of_lt h.pos) (Nat.le_succ _)))
  apply nat_bound
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ)
    (widthWork (rightAt p m a).width (leftAt p m a v).width))
  apply (he.trans h5).trans
  have h6 := real_times (by positivity) (cast_bound (h.width hv))
    (le_refl ((z:ℝ)^(29369400+1+1)))
  rw [show 3+(29369400+1+1) = 29369405 by decide] at h6
  exact h6

theorem all_count_bound (h : Grid p m a z) (hb : Ready b)
    (L : Physical p m a α v) (hl : Bounded L z) (hv : v ≤ tailRows p m a) :
    countSchedule b L ≤ z^29369407 := by
  unfold countSchedule
  have hh (u : Level p (directRows p m a)) (_ : u ∈ Finset.univ) :=
    level_count_bound h hb L hl hv (Nat.le_of_lt_succ u.isLt)
  apply (Finset.sum_le_card_nsmul _ _ _ hh).trans
  rw [Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have hu := times h.ell_bound (le_refl (z^29369405))
  rwa [show 2+29369405=29369407 by decide] at hu

omit [DecidableEq α] in
theorem pass_storage (h : Grid p m a z) (L : Physical p m a α v)
    (hl : Lengths L z) (hv : v ≤ tailRows p m a)
    (s : copiesOf b a) (g : Name p (directRows p m a)) :
    storage L (Phys.adapter p b s.2.1 (candidate b a) g s.2.2) g
      (rightAt p m a) (leftAt p m a v) ≤ z^26604804 :=
  (peak b (candidate b a) g L (rightAt p m a) (leftAt p m a v) s).trans
    (h.peak_width L hv hl)

end Word3.Probe.Axes
