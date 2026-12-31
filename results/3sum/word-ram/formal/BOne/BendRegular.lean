import BOne.BendBounds
import BOne.BendSmooth

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Common regularity interface for the angular integrands. -/
variable {d p q k t T U a b x y ε : ℝ}

def mass (d p q _k t : ℝ) := Z d p q t
def moment (d p q _k t : ℝ) := Z d p q t * t^2
def initial (d p q _k t : ℝ) := term d p q t
def bound (v : Quad) := ceiling v.2.1 v.2.2.1 v.2.2.2
def well (v : Quad) := 0 < v.2.1

structure Regular (F : Fn) : Prop where
  meas : ∀ v : Quad, Measurable (slice F v)
  fixed : ∀ {v : Quad}, well v → ∀ t : ℝ, 0 < t → ContinuousAt (fun u => slice F u t) v
  angular : ∀ {v : Quad}, well v → ∀ t : ℝ, 0 < t → ContinuousAt (slice F v) t
  est : ∀ {v : Quad}, well v → ∀ t ∈ Ioc (0:ℝ) 1, ‖slice F v t‖ ≤ bound v

theorem Zbound' (hp : 0 < p) (ht : 0 < t) (d q k : ℝ) :
    Z d p q t ≤ ceiling p q k := by
  refine (Zbound hp ht d q).trans ?_
  unfold ceiling
  apply le_add_of_nonneg_of_le (by positivity)
  exact (div_le_div_of_nonneg_right (show (4:ℝ) ≤ 132 by norm_num) (sq_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg k)))

theorem good_mass : Regular mass where
  meas _ := Z_meas ..
  fixed _ _ ht := Z_cont continuousAt_fst (continuousAt_fst.comp continuousAt_snd)
    (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)) continuousAt_const ht
  angular _ _ ht := Z_cont continuousAt_const continuousAt_const continuousAt_const (continuousAt_id' _) ht
  est hv t ht := by
    rw [slice,mass,Real.norm_of_nonneg (Znn ..)]
    exact Zbound' hv ht.1 ..

theorem good_moment : Regular moment where
  meas _ := (Z_meas ..).mul (measurable_id'.pow_const (2:ℕ))
  fixed hv t ht := (good_mass.fixed hv t ht).mul continuousAt_const
  angular hv t ht := (good_mass.angular hv t ht).mul ((continuousAt_id' t).pow 2)
  est hv t ht := by
    rw [slice,moment,Real.norm_of_nonneg (mul_nonneg (Znn ..) (sq_nonneg _))]
    exact (mul_le_of_le_one_right (Znn ..) (unit_sq ht)).trans (Zbound' hv ht.1 ..)

theorem good_first : Regular first where
  meas v := by
    unfold slice first
    apply (Z_meas ..).mul
    unfold drift
    fun_prop
  fixed _ _ ht := first_cont continuousAt_fst (continuousAt_fst.comp continuousAt_snd)
    (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd))
    (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)) continuousAt_const ht
  angular _ _ ht := first_cont continuousAt_const continuousAt_const continuousAt_const
    continuousAt_const (continuousAt_id' _) ht
  est hv _ ht := first_bound hv ht ..

theorem good_second : Regular second where
  meas v := by
    unfold slice second
    apply Measurable.sub
    · apply (Z_meas ..).mul
      fun_prop
    apply ((Z_meas ..).mul (M_meas ..)).mul
    unfold drift
    fun_prop
  fixed hv _ ht := second_cont continuousAt_fst (continuousAt_fst.comp continuousAt_snd)
    (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd))
    (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)) continuousAt_const ht hv
  angular hv _ ht := second_cont continuousAt_const continuousAt_const continuousAt_const
    continuousAt_const (continuousAt_id' _) ht hv
  est hv _ ht := second_bound hv ht ..

theorem kernel_at {S : Type*} [TopologicalSpace S] {f g : S → ℝ} {s : S}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) :
    ContinuousAt (fun x => kernel (f x) (g x)) s :=
  kernel_cont.continuousAt.comp (f:=fun x => (f x,g x)) (x:=s) (hf.prodMk hg)

theorem good_initial : Regular initial where
  meas v := by unfold slice initial term rad;fun_prop
  fixed _ _ ht := by
    unfold slice initial term
    apply ContinuousAt.div_const
    apply ContinuousAt.neg
    apply kernel_at (by fun_prop)
    unfold rad;fun_prop (disch:=positivity)
  angular _ _ ht := by
    unfold slice initial term
    apply ContinuousAt.div _ (by fun_prop) (by positivity)
    apply ContinuousAt.neg
    apply kernel_at (by fun_prop)
    unfold rad;fun_prop (disch:=positivity)
  est _ _ _ := (term_bound ..).trans (ceil_one ..)

end BOne.Bend
