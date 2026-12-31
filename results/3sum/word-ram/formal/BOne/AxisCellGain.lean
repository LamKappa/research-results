import BOne.AxisCap

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! A charge gain is the limit of ordinary gains. -/
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} (h : CATZero X)
    (A : Prices.Atlas K X) {S : Finset X} {x y : X}

def interim (T : ConeData X) (h : CATZero X) (S : Finset X) (x z : X) (t : ℝ) :=
  insert (T.scale (step t) x) (insert (T.scale t (high T h x z t)) S)

def small_gain (T : ConeData X) (h : CATZero X) (A : Prices.Atlas K X)
    (S : Finset X) (x z : X) (t : ℝ) :=
  inc A (interim T h S x z t) (T.scale (step t) (high T h x z t))/t^3

theorem absorb_segment (A : Prices.Atlas K X) (hs : T.vertex ∈ S) (z : X)
    {r s : ℝ} (hr : 0 < r) (he : r ≤ s) (hz : T.scale s z ∈ S) :
    Diagonal.cost A (insert (T.scale r z) S) = Diagonal.cost A S := by
  have h1 := factor T hr (hr.trans_le he) he z
  exact insert_free A hs hz (div_nonneg hr.le (hr.trans_le he).le)
    ((div_le_one (hr.trans_le he)).mpr he) _ h1.1 h1.2

theorem increment_identity (hs : T.vertex ∈ S) (x y : X) {t u : ℝ}
    (ht : 0 < t) (he : t ≤ u) :
    inc A (insert (T.scale u x) (insert (T.scale t y) S)) (T.scale u y) =
    (two T A S x y u-two T A S x y t) -
      inc A (insert (T.scale t x) (insert (T.scale t y) S)) (T.scale u x) := by
  have e (x y : X) :
      Diagonal.cost A (insert (T.scale u x) (insert (T.scale t x) (insert y S))) =
      Diagonal.cost A (insert (T.scale u x) (insert y S)) := by
    rw [insert_comm]
    exact absorb_segment A (mem_insert_of_mem (mem_insert_of_mem hs))
      x ht he (mem_insert_self ..)
  unfold inc two
  rw [e x,insert_comm (T.scale u x) (T.scale t y),e y,insert_comm (T.scale u y) (T.scale u x)]
  ring

theorem scaled_eq (hom : Homogeneous T A) (e : ∀ z, T.pairing x z+T.pairing y z=0)
    (hs : T.vertex ∈ S) (z : X) {t : ℝ} (ht : 0 < t) :
    small_gain T h A S x z t =
    slopeTwo (two T A S x (high T h x z t)) t - inc A (short T h S y z t) x := by
  rw [small_gain,interim,increment_identity A hs x _ ht (u:=step t) (le_add_of_nonneg_right (by positivity)),
    sub_div,slopeTwo,←moved_eq h A hom e _ _ ht,lowerList]

def charge_gain (T : ConeData X) (A : Prices.Atlas K X) (S : Finset X) (x z : X) :=
  J A T S x - J A T (insert z S) x

theorem gain_limit (hom : Homogeneous T A) (disc : Disciplined A)
    (e : ∀ z, T.pairing x z+T.pairing y z=0) (hs : T.vertex ∈ S)
    (hy : y ∈ S) (z : X) :
    Tendsto (small_gain T h A S x z) (𝓝[>] 0) (𝓝 (charge_gain T A S x z)) := by
  have hx : Horizontal T x := ⟨y,e⟩
  have hy' : Horizontal T y := ⟨x,fun z => (add_comm _ _).trans (e z)⟩
  refine ((secant_limit h A hom disc hs hx z).sub
    (short_lim h A disc hom hs hy' hy x z)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (scaled_eq h A hom e hs z ht).symm

end BOne.Axis
