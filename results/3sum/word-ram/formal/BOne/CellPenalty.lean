import BOne.CellSplit

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! The penalty and the objective are linear in the *unnormalized*
cell measures. The suprema will be taken only at positive mass. -/
open Planar Gauss Real Tilt MeasureTheory
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Model K X} {H : Frame M.T E} {x y z : X}
  {r s t a b c : ℝ}

def rate (ε r : ℝ) := max 1 (1/2+ε/r)
def fee (N : Finset E) (e i j k : E) (r s t ε : ℝ) :=
  rate ε r * bill N e i + rate ε s * bill N e j + rate ε t * bill N e k

def net (M : Model K X) (H : Frame M.T E) (N : Finset E) (e : E)
    (x y z : X) (i j k : E) (r s t ε : ℝ) :=
  deficit M H N e x y z i j k r s t - ε * fee N e i j k r s t ε

theorem rate_one (ε r : ℝ) : 1 ≤ rate ε r := le_max_left ..
theorem rate_pos (ε r : ℝ) : 0 < rate ε r := one_pos.trans_le (rate_one ..)
theorem rate_eq {ε : ℝ} (hr : 0 < r) (h : 2*ε ≤ r) : rate ε r=1 := by
  apply max_eq_left
  have hv : ε/r ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith)
  linarith

theorem rate_margin {ε : ℝ} (r : ℝ) : ε/r ≤ rate ε r :=
  (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/2)).trans (le_max_right ..)

variable (N : Finset E) (e i j k : E) (r s t ε : ℝ)

theorem fee_nn : 0 ≤ fee N e i j k r s t ε :=
  add_nonneg (add_nonneg (mul_nonneg (rate_pos ..).le (bill_bounds ..).1)
    (mul_nonneg (rate_pos ..).le (bill_bounds ..).1))
    (mul_nonneg (rate_pos ..).le (bill_bounds ..).1)

theorem net_le (hε : 0 ≤ ε) :
    net M H N e x y z i j k r s t ε ≤ deficit M H N e x y z i j k r s t :=
  sub_le_self _ (mul_nonneg hε (fee_nn ..))

theorem net_bound (hε : 0 ≤ ε) (fl : Flat K) (d : Rig M H x y z r s t) :
    net M H N e x y z i j k r s t ε ≤ mass N e :=
  (net_le _ _ _ _ _ _ _ _ _ hε).trans (d.deficit_mass fl N e i j k)

theorem split_net {n : E} (hn : n ≠ 0) :
    net M H (insert n N) e x y z i j k r s t ε +
    net M H (insert (-n) N) e x y z i j k r s t ε =
    net M H N e x y z i j k r s t ε := by
  unfold net fee
  rw [sub_add_sub_comm,split_deficit N e M H hn,←split_bill N e hn i,
    ←split_bill N e hn j,←split_bill N e hn k]
  ring

omit [BorelSpace E] in
theorem net_cycle :
    net M H N e y z x j k i s t r ε = net M H N e x y z i j k r s t ε := by
  rw [net,net,deficit_cycle]
  unfold fee
  ring

end BOne.Cell
