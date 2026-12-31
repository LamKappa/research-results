import DD.Survival
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
The substitution p = exp(-t) turns dp/p into -dt. Use antiderivatives
for every integrand used below. All are finite sums of smooth functions.
Bounds are proved by the mean value theorem, with the tail limit explicit.
-/
namespace DD.Clock
open Filter Finset
open scoped Topology
noncomputable section

def Area (l r : ℝ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ T : ℝ → ℝ, (∀ t, HasDerivAt T (-(f t)) t) ∧ T l - T r = z

def Tail (l : ℝ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ T : ℝ → ℝ, (∀ t, HasDerivAt T (-(f t)) t) ∧ T l = z ∧ Tendsto T atTop (𝓝 0)

variable {l r z y : ℝ} {f g : ℝ → ℝ}

theorem Area.le (a : Area l r f z) (b : Area l r g y) (h : l ≤ r)
    (q : ∀ t, l ≤ t → t ≤ r → f t ≤ g t) : z ≤ y := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  have d (t) : HasDerivAt (fun s => u s - v s) (-f t - -g t) t := (hu t).sub (hv t)
  have hm : MonotoneOn (fun s => u s - v s) (Set.Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun t _ => (d t).continuousAt.continuousWithinAt
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(d t).deriv]
      have e := interior_subset ht
      exact sub_nonneg.mpr (neg_le_neg (q t e.1 e.2))
  have step : u l - v l ≤ u r - v r := hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  linarith

theorem Area.add (a : Area l r f z) (b : Area l r g y) :
    Area l r (fun t => f t + g t) (z+y) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  refine ⟨fun s => u s + v s,fun t => ?_,by ring⟩
  rw [neg_add]
  exact (hu t).add (hv t)

theorem Area.sub (a : Area l r f z) (b : Area l r g y) :
    Area l r (fun t => f t - g t) (z-y) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  refine ⟨fun s => u s - v s,fun t => ?_,by ring⟩
  rw [show -(f t - g t) = -f t - -g t by ring]
  exact (hu t).sub (hv t)

theorem Area.scale (a : Area l r f z) (c : ℝ) : Area l r (fun t => c*f t) (c*z) := by
  obtain ⟨u,hu,rfl⟩ := a
  refine ⟨fun s => c * u s,fun t => ?_,by ring⟩
  rw [← mul_neg]
  exact (hu t).const_mul c

theorem Tail.area (a : Tail l f z) (b : Tail r f y) : Area l r f (z-y) := by
  obtain ⟨u,hu,rfl,ua⟩ := a
  obtain ⟨v,hv,rfl,va⟩ := b
  have d : ∀ t, HasDerivAt (fun s => u s - v s) 0 t := by
    intro t
    have hh := (hu t).sub (hv t)
    rw [sub_self] at hh
    exact hh
  have hx (s t : ℝ) : u s - v s = u t - v t := by
    have dex : Differentiable ℝ (fun s => u s - v s) := fun p => (d p).differentiableAt
    exact is_const_of_deriv_eq_zero dex (fun p => (d p).deriv) s t
  have e : u r - v r = 0 := by
    have h := tendsto_const_nhds (x := u r - v r) (f := (atTop : Filter ℝ))
    have he : (fun _ : ℝ => u r - v r) = fun s => u s - v s := funext (hx r)
    rw [he] at h
    simpa using tendsto_nhds_unique h (ua.sub va)
  exact ⟨u,hu,by rw [sub_eq_zero.mp e]⟩

theorem decay_deriv (a t : ℝ) : HasDerivAt (decay a) (decay a t * (-a)) t := by
  have hh := ((hasDerivAt_id' t).const_mul a).neg.exp
  rw [mul_one] at hh
  exact hh

theorem decay_limit {a : ℝ} (ha : 0 < a) : Tendsto (decay a) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)

theorem tail_decay {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Tail t (decay a) (decay a t / a) := by
  refine ⟨fun u => decay a u / a,fun u => ?_,rfl,?_⟩
  · have e := (decay_deriv a u).div_const a
    rw [show decay a u * -a / a = -decay a u by field_simp] at e
    exact e
  · simpa using (decay_limit ha).div_const a
end
end DD.Clock
