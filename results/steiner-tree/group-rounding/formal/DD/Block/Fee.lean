import DD.Block.Move
import DD.Block.Interval
import DD.Block.Sieve
import DD.Early.Sole

namespace DD.Block
open KSum Finset Twig Early Budget Clock
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {X Y Z : Branch V} {u : ℝ}

def bits (A : World V ι) (X Y : Branch V) :=
  three A.J A.G A.x X.v Y.v (trigger Y.t)

def reward (A : World V ι) (X Y : Branch V) :=
  1/100 * bits A X Y * max 0 (min X.w Y.r - heightAfter Y.t Y.w)

namespace Rung
variable (s : Rung A X Y)
include s

theorem first : X.v ∈ A.U := s.good.rep
theorem second : Y.v ∈ A.U := s.below.rep
theorem finger : trigger Y.t ∈ A.U := s.below.sub (hits _)
theorem weight : 0 ≤ bits A X Y := by
  have m := A.rates.toCover
  exact add_nonneg (add_nonneg (pair_bounds m s.first s.second).1
    (pair_bounds m s.first s.finger).1) (pair_bounds m s.second s.finger).1

theorem reward_nonneg : 0 ≤ reward A X Y :=
  mul_nonneg (mul_nonneg (by norm_num) s.weight) (le_max_left ..)

theorem width (r : Rung A Y Z) (a : Band u X) (b : Band u Y) :
    u/2 ≤ max 0 (min X.w Y.r-heightAfter Y.t Y.w) := by
  have y0 := (arithmetic s.leaf a.1 a.2).2.2
  have m : 87/100*u ≤ min X.w Y.r := le_min (by linarith only [a.1,y0]) (r.low b)
  have l : heightAfter Y.t Y.w ≤ 23/100*u :=
    r.falls.trans (max_le (by linarith) (by linarith only [r.under b,b.1]))
  exact le_max_of_le_right (by linarith only [m,l,y0])

theorem quiet (r : Rung A Y Z) (a : Band u X) (b : Band u Y)
    (small : reward A X Y < u/1000000) : Clear A X.v Y.v Z.v := by
  have u0 : 0 < u := by linarith only [s.reward_nonneg,small]
  have g := mul_le_mul_of_nonneg_left (s.width r a b)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/100) s.weight)
  have low : bits A X Y ≤ 1/100 := by
    apply le_of_mul_le_mul_right _ u0
    unfold reward at small
    linarith only [small,g,u0]
  rw [bits,r.trig,three] at low
  have m := A.rates.toCover
  have ab : 0 ≤ both A X.v Y.v := (pair_bounds m s.first s.second).1
  have ac : 0 ≤ both A X.v Z.v := (pair_bounds m s.first r.second).1
  have bc : 0 ≤ both A Y.v Z.v := (pair_bounds m s.second r.second).1
  change both A X.v Y.v + both A X.v Z.v + both A Y.v Z.v ≤ _ at low
  constructor <;> linarith only [ab,ac,bc,low]
end Rung
end
end DD.Block
