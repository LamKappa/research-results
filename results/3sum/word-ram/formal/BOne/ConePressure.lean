import BOne.ConeWidths

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! A homogeneous atlas supplies the full directional derivative of Q
in the direction where every fee increases at unit speed. -/
open Rectangle Rectangle.Multi Press
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Infinite K]
  (T : ConeData X) (A : Prices.Atlas K X) (x : I → X)

def shift (s : I → ℝ) (u : ℝ) := fun i => s i + u
def pressure := Multi.Q A T.vertex x

omit [Infinite K] in
theorem pressure_eq :
    pressure T A x =
      price (Profile.point A (sites T.vertex x)) (rate T A x) := rfl

theorem pressure_cont (live : Live T x) {s : I → ℝ} (hs : Pos s) :
    ContinuousAt (pressure T A x) s :=
  Press.cont _ (Profile.point_mono A _) (Live.pos T A x live) hs

theorem scale_Q (live : Live T x) {s : I → ℝ} (hs : Pos s)
    {r : ℝ} (hr : 0 < r) :
    pressure T A x (r • s) = pressure T A x s - rate T A x * Real.log r :=
  Q_scale A _ _ _ hs (Live.pos T A x live) hr

theorem constant (live : Live T x) (hom : Homogeneous T A)
    (s : I → ℝ) (hs : Pos s) (r u : ℝ) (hr : 0 < r) (hu : 0 < u) :
    let y := T.scale r ∘ feeSites T x s
    pressure T A y (fun _ => r) - pressure T A y (fun _ => r+u) =
      r * values T A x s * Real.log (1 + u/r) := by
  intro y
  have lv : Live T y := Live.scale T _ (Live.shift T x live hs) hr
  have q : (fun _ : I => r+u) = (1+u/r) • (fun _ => r) := by
    funext i
    change r+u=(1+u/r)*r
    field_simp
  rw [q,scale_Q T A y lv (fun _ => hr) (by positivity)]
  rw [show rate T A y = r * values T A x s from rate_scale T A _ hom hr]
  ring

theorem pressure_bounds (live : Live T x) (hom : Homogeneous T A)
    (s : I → ℝ) (hs : Pos s) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ i, a ≤ s i) (hhi : ∀ i, s i ≤ b) (u : ℝ) (hu : 0 < u) :
    a * values T A x s * Real.log (1+u/a) ≤ pressure T A x s - pressure T A x (shift s u) ∧
    pressure T A x s - pressure T A x (shift s u) ≤ b * values T A x s * Real.log (1+u/b) := by
  have lv {r : ℝ} (hr : 0 < r) := Live.pos T A _ (Live.scale T _ (Live.shift T x live hs) hr)
  have inside (i) : (T.scale a ∘ feeSites T x s) i = T.scale (a/s i) (x i) := by
    rw [Function.comp_apply,feeSites,T.scale_mul ha.le (inv_nonneg.mpr (hs i).le),div_eq_mul_inv]
  have outside (i) : x i = T.scale (s i/b) ((T.scale b ∘ feeSites T x s) i) := by
    have hi := hs i
    rw [Function.comp_apply,feeSites,T.scale_mul hb.le (by positivity),
      T.scale_mul (by positivity) (by positivity),
      show (s i/b)*(b*(s i)⁻¹)=1 by field_simp,T.scale_one]
  rw [←constant T A x live hom s hs a u ha hu,←constant T A x live hom s hs b u hb hu]
  constructor
  · refine Q_contract A T.vertex x _ s (fun _ => a) (fun i => a/s i)
      (fun i => div_nonneg ha.le (hs i).le) (fun i => (div_le_one (hs i)).mpr (hlo i))
      ?_ ?_ (fun i => (div_mul_cancel₀ _ (hs i).ne').le) hs (fun _ => ha)
      (Live.pos T A x live) (lv ha) hu.le
    · intro i
      rw [inside,length T (div_nonneg ha.le (hs i).le)]
    intro i
    rw [inside,small T (div_nonneg ha.le (hs i).le) ((div_le_one (hs i)).mpr (hlo i))]
  refine Q_contract A T.vertex _ x (fun _ => b) s (fun i => s i/b)
    (fun i => div_nonneg (hs i).le hb.le) (fun i => (div_le_one hb).mpr (hhi i))
    ?_ ?_ (fun i => (div_mul_cancel₀ _ hb.ne').le) (fun _ => hb) hs
    (lv hb) (Live.pos T A x live) hu.le
  · intro i
    exact (congrArg (dist T.vertex) (outside i)).trans (length T (div_nonneg (hs i).le hb.le) _)
  intro i
  exact (congrArg (fun y => dist y ((T.scale b ∘ feeSites T x s) i)) (outside i)).trans
    (small T (div_nonneg (hs i).le hb.le) ((div_le_one hb).mpr (hhi i)) _)

theorem along (live : Live T x) (hom : Homogeneous T A)
    (s : I → ℝ) (t : ℝ) (hs : Pos (shift s t)) :
    HasDerivWithinAt (fun r => pressure T A x (shift s r))
      (-values T A x (shift s t)) (Set.Ioi t) t := by
  obtain ⟨a,b,ha,hb,_,_,h⟩ := Filtration.constants hs
  apply Energy.right_derivative ha hb
  intro u hu
  have eq : shift s (t+u) = shift (shift s t) u := by ext;simp [shift,add_assoc]
  rw [eq]
  exact pressure_bounds T A x live hom _ hs a b ha hb (fun i => (h i).1)
    (fun i => (h i).2) u hu

end BOne.Radial
