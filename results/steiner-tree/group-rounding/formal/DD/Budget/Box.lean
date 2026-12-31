import DD.Budget.Shift
namespace DD.Budget
noncomputable section
open Simple

/-- A nonnegative, bounded layer price with no tail beyond H. -/
structure Bound (f : ℝ → ℝ) (H c : ℝ) : Prop where
  edge : ∀ x, 0 < x → H < x → f x = 0
  range : ∀ x, 0 < x → 0 ≤ f x ∧ f x ≤ c

variable {H c d K u : ℝ} {f g : ℝ → ℝ}
namespace Bound

theorem width_bounds (b : Bound f H c) :
    0 ≤ width f ∧ width f ≤ c * max 0 H := spatial_expr _ b.range b.edge

theorem nn (b : Bound f H c) : 0 ≤ width f := b.width_bounds.1
theorem pos (b : Bound f H c) : 0 ≤ c := (b.range 1 zero_lt_one).1.trans (b.range _ zero_lt_one).2

theorem nonneg (b : Bound f H c) {t : ℝ} (h : 0 < t) : 0 ≤ f t := (b.range _ h).1
theorem le (b : Bound f H c) {t : ℝ} (h : 0 < t) : f t ≤ c := (b.range _ h).2

theorem add (a : Bound f H c) (b : Bound g K d) :
    Bound (fun x => f x+g x) (max H K) (c+d) := by
  refine ⟨?_,fun x px =>
      ⟨add_nonneg (a.nonneg px) (b.nonneg px),add_le_add (a.le px) (b.le px)⟩⟩
  intro x px r
  rw [a.edge x px ((le_max_left ..).trans_lt r),b.edge x px ((le_max_right ..).trans_lt r),add_zero]

theorem scale (a : Bound f H c) (k : 0 ≤ u) :
    Bound (fun x => u*f x) H (u*c) := by
  refine ⟨?_,fun x px => ⟨mul_nonneg k (a.nonneg px),mul_le_mul_of_nonneg_left (a.le px) k⟩⟩
  intro x px r;rw [a.edge x px r,mul_zero]

theorem bar (a : ℝ) : Bound (upto a) a 1 :=
  ⟨fun _ _ r => ite_eq_right r.not_ge, fun x _ => ⟨upto_nonneg a x,upto_le a x⟩⟩

theorem compare (a : Bound f H c) (b : Bound g K d)
    (h : ∀ t, 0 < t → f t ≤ g t) : width f ≤ width g :=
  width_le (c:=d) (u:=max H K) h (fun t k z =>
    (a.edge t z ((le_max_left ..).trans_lt k)).trans
      (b.edge t z ((le_max_right ..).trans_lt k)).symm)
      (fun _ z => (sub_le_self _ (a.nonneg z)).trans (b.le z))

theorem cut (a : Bound f H c) (k : ℝ) : Bound (strip f k) k c := by
  refine ⟨fun _ _ h => ite_eq_right h.not_ge,?_⟩
  intro x hx
  rw [strip]; split
  · exact a.range x hx
  · exact ⟨le_rfl,a.pos⟩

theorem drop (a : Bound f H c) (hu : 0 ≤ u) :
    Bound (fun t => f (t+u)) H c :=
  ⟨fun t e h => a.edge _ (by linarith) (by linarith),
    fun t e => a.range _ (by linarith)⟩

theorem shift (a : Bound f H c) (b : Bound g K d)
    (simple : Simple f) (hu : 0 ≤ u)
    (h : ∀ t, 0 < t → f (t+u) ≤ g t) :
    width f - c*u ≤ width g := by
  let T := max H 0
  have q : ∀ x, T < x → f x = 0 :=
    fun _ v => a.edge _ ((le_max_right ..).trans_lt v) ((le_max_left ..).trans_lt v)
  have fee := (a.drop hu).compare b h
  rw [simple.finite_shift hu q] at fee
  have tol := (a.cut u).width_bounds.2
  rw [max_eq_right hu] at tol
  linarith
end Bound

theorem clip_length {a : ℝ} (h : 0 ≤ a) (b : ℝ) : width (slab a b) = max 0 (b-a) := by
  rw [width_slab]
  simp only [min_def,max_def];split_ifs <;> linarith

end
end DD.Budget
