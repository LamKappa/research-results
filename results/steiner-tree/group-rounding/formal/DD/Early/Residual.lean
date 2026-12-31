import DD.Early.Gap
import DD.Early.Single
/-! Strong extra payment in (9) below the low breakpoint and the request (6)
above the high breakpoint are disjoint parts of one residual signal. -/
namespace DD.Early.Site
open KSum Finset Twig Budget Price Clock
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {l r h D : ℝ} {v : V}

namespace Readout
variable (m : Readout c h l r v)
include m

theorem cut_mono (hi : h ≤ D) :
    Monotone (fun S => c.after S - ((r-l)*missed v S + usable c.tree c.w D S)) := by
  have eq (S) : c.after S - ((r-l)*missed v S + usable c.tree c.w D S) =
      min D (c.after S) - (r-l)*missed v S := by
    change c.after S - ((r-l)*missed v S + max 0 (c.after S-D)) = _
    rw [slack_diff];ring
  intro S T sub
  dsimp only
  rw [eq,eq]
  have e := min_le_min (le_refl D) (c.afterMono sub)
  rcases m.order.eq_or_lt with v0|p
  · simpa [v0] using e
  by_cases y : v ∈ S
  · rw [missed,missed,ite_eq_left y,ite_eq_left (sub y)]
    exact sub_le_sub_right e _
  by_cases z : v ∈ T
  · have u := (min_le_right D (c.after S)).trans (m.no S p y)
    have q := le_min (m.floor.trans hi) (m.yes T p z)
    rw [missed,missed,ite_eq_right y,ite_eq_left z];linarith
  · simp [missed,y,z,e]

theorem residual (ok : c.OK A) (hd : h ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    (r-l) * (q t^2*A.co c.second v t) + c.stake A 1 D t ≤ c.innerRed A t := by
  have c2 : c.second ∈ A.U := ok.part.right.rep
  have vU := ok.part.sub m.mem
  have e := red_split (f:=c.after) (g:=fun S => (r-l)*missed v S+usable c.tree c.w D S)
    c2 (m.cut_mono hd) ht
  have pair : A.mean t (fun S => missed c.second S*missed v S) =
      decay (A.μ {c.second,v}) t := joint_miss c2 vU
  have z := ok.crop_nn D ht
  have left := mul_le_of_le_one_left z (p_le ht)
  rw [stake,pow_one]
  apply le_trans (add_le_add le_rfl left)
  rw [World.co_eq c2 vU,excess]
  change _ + red A c.second (usable c.tree c.w D) t ≤ red A c.second c.after t
  refine le_trans (le_of_eq ?_) e
  simp only [red,mul_add,Lin.add,Lin.mul]
  have u : A.mean t (fun S => (1-missed c.second S)*((r-l)*missed v S)) =
      (r-l)*(p t - decay (A.μ {c.second,v}) t) := by
    rw [←pair,←missPrice A vU t,←Lin.sub,←Lin.mul]
    exact A.cut fun _ _ => by ring
  rw [u,missPrice A vU t]
  unfold World.μ q p;ring

theorem reserved (ok : c.OK A) (hd : h ≤ D) :
    (r-l)*A.paidPair c.second v 0 + c.tender A 1 D ≤
    Budget.early (c.innerRed A) := by
  rw [World.paidPair,bonus,tender,←Lin.mul,←Lin.add]
  refine Budget.compare (by fun_prop) (red_cont ..) ?_
  intro t nt
  rw [pow_zero,one_mul]
  exact m.residual ok hd nt.1.le

theorem high_paid (ok : c.OK A) (hd : h ≤ D) :
    (r-l)*A.paidPair c.second v 0 + E*max 0 (c.V'-D) ≤
      Budget.early (c.innerRed A) + allot A 1 c.tree c.w D :=
  by linarith only [m.reserved ok hd,ok.loan1 D]

end Readout
end
end DD.Early.Site
