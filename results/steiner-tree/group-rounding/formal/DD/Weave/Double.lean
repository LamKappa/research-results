import DD.Weave.Split
import DD.Late.Back
namespace DD.Weave
open Finset Budget KSum Twig Price Early
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {R : ℝ} {c : Site V}

def daylight (A : World V ι) (c : Site V) : Funds :=
  if Late.cherry c.i && Late.cherry c.j then twinMoney A c
  else if Late.cherry c.i || Late.cherry c.j then nearby A c else plainMoney A c
def doubles (A : World V ι) (c : Site V) :=
  (daylight A c).add (afterhours c)

theorem overnight (h : c.OK A) (sz : c.tree.cost ≤ R)
    (l : Inner c.i) (r : Inner c.j) : Dark A R c (afterhours c) := by
  have k := h.part
  have raw : Late.quota (A.rate c.tree) c.i c.j = reserve := by
    rw [Late.quota,Late.send,(Late.inner_iff _).mpr l,(Late.inner_iff _).mpr r]
    rfl
  have fee : rebate A R c = A.bank (Late.gain R c.i c.a c.j c.b) reserve := by
    rw [rebate,Late.rebate,raw]
  have n := div_nonneg (mul_nonneg (Δ_pos (A.rate c.tree)) h.x0) (by norm_num : (0:ℝ) ≤ 3)
  change 0 ≤ A.extra c.tree*c.left/3 at n
  have x : 0 ≤ A.extra c.i*c.u := mul_nonneg (Δ_pos _) (le_max_left ..)
  have y : 0 ≤ A.extra c.j*c.v' := mul_nonneg (Δ_pos _) (le_max_left ..)
  unfold Dark
  rw [afterhours];split
  · rename_i i
    split <;> rename_i j
    · have g := Late.cc_support k i j sz
      change (A.slice c.tree*(29/1000)+(1-A.slice c.tree)*(50/1000)) *
        Late.joint c.i c.a c.j c.b ≤ rebate A R c +
        2/3*(A.extra c.i*c.u+A.extra c.j*c.v') at g
      dsimp only [levy]
      linarith only [g,n]
    · have g := Late.cy_support k i r sz
      rw [fee]
      change (A.slice c.tree*(54/100*e)+(1-A.slice c.tree)*(2*e)) *
        Late.across c.i c.a c.j c.b ≤ _ + 2/3*(A.extra c.i*c.u) at g
      dsimp only [levy]
      linarith only [g,n,y]
  · split
    · rename_i j
      have g := Late.yc_support k j l sz
      rw [fee]
      change (A.slice c.tree*(54/100*e)+(1-A.slice c.tree)*(2*e)) *
        Late.across c.j c.b c.i c.a ≤ _ + 2/3*(A.extra c.j*c.v') at g
      dsimp only [levy]
      linarith only [g,n,x]
    · simp only [uniform,mul_zero,add_zero]
      exact add_nonneg (available0 h _) (reserve0 h)

theorem double_budget (h : c.OK A) (sz : c.tree.cost ≤ R)
    (l : Inner c.i) (r : Inner c.j) : Priced A R c (doubles A c) := by
  refine unite ?_ (overnight h sz l r)
  rw [daylight];split
  · rename_i e
    have q := (Bool.and_eq_true ..).mp e
    exact compensation h q.1 q.2
  · split
    · exact near_money h
    · exact full_money .. 

end
end DD.Weave
