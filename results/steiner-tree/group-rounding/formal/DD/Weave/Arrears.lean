import DD.Weave.Start
import DD.Weave.Measured
import DD.Weave.Interval
namespace DD.Weave
open KSum Tile Tile.Kind Price Early Twig Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {z : V} {c : Site V}
    {t : BTree V} {w L p : ℝ} {n : Note}

def arrear (a : Job) (b : Geo) := if Signal.moneyFlag a then a.arrears b else 0

def present' {V : Type} (c : Site V) (t : BTree V) (w d : ℝ) :=
  let p' := Late.near c.tree c.w-d
  let y := min c.left t.near
  e*savings p' c.w y + e₃*max 0 (reachCost p' c.w y-w)
namespace Wire
variable (h : Wire A c z t w)
include h

theorem pay_arrears (ok : Legal A p c.tree c.w L n) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    a.arrears b ≤ present' c t w (n.angle * Late.near c.tree c.w)
      + (e+2*e₃)*excess t.near w + e₃*over c.left c.w := by
  intro a b
  let p' := Late.near c.tree c.w - n.angle*Late.near c.tree c.w
  let q := b.t-b.q
  have u := (h.input ok)
  have hi : (roof a.panel:ℝ)*b.t ≥ b.q := u.highBound
  have lo : (Tile.low a.panel:ℝ)*b.t ≤ b.q := u.lowBound
  have a1 : a.earlyEnd b ≤ q := sub_le_sub_left hi _
  have a2 : q ≤ a.lateEnd b := sub_le_sub_left lo _
  have a0 : 0 ≤ a.earlyEnd b := by
    have b0 : 0 ≤ b.t := add_nonneg h.head.x0 h.head.z0
    have x : (Tile.roof a.panel:ℝ) ≤ 7/10 := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using
        (Rat.cast_le (K:=ℝ)).mpr (partitions a.panel).2.2
    exact sub_nonneg.mpr (mul_le_of_le_one_left b0 (by linarith))
  have ml : q ≤ p' := by
    have s := (drops h.head ok).2
    have e : b.q = shortAngle c n := rfl
    have g : b.t = c.left+c.z := rfl
    have l : Late.near c.tree c.w = c.w+c.left := by rw [Late.near,h.head.sort]
    unfold q p'
    rw [g,e];linarith only [s,l,(extra_slice h.head).1]
  have same (d : c.z = c.w) : p' = q := by
    change _ = c.left+c.z - n.angle * (c.left+c.z)
    rw [d];unfold p';rw [Late.near,h.head.sort,add_comm c.w]
  have nn := excess0 t.near w
  have f : b.W + excess t.near w = w := (arm_eq t w).1.symm
  have g : b.H = t.near + excess t.near w :=
    eq_add_of_sub_eq' (show b.H-excess t.near w = t.near from (arm_eq t w).2.symm) |>
      fun e => e.trans (add_comm ..)
  have dm : min c.left b.H ≤ min c.left t.near + excess t.near w := by
    rw [←min_add_add_right,g]
    exact min_le_min (le_add_of_nonneg_right nn) le_rfl
  have res := prebill (W:=b.W) h.head.x0 a0 a1 a2 ml (show c.z=min c.w c.left from rfl)
    h.head.w0 same (min_le_left ..) nn dm
  rw [f,(extra_slice h.head).1] at res
  exact res

theorem reclaim (ok : Legal A p c.tree c.w L n) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    arrear a b ≤ taken c a.toRole n + (e+2*e₃)*excess t.near w +
      e₃*over c.left c.w := by
  intro a b
  have j : (a.j == C) = Late.cherry t := Bool.eq_iff_iff.mpr (uses_cherry A p t)
  rw [arrear,Signal.moneyFlag,j,taken,present,h.data,h.head.sort]
  have k := h.pay_arrears ok
  change (if (sendMore a.toRole && Late.cherry t) then a.arrears b else 0) ≤
    (if sendMore a.toRole then
      (if Late.cherry t then present' c t w (n.angle*Late.near c.tree c.w) else 0) else 0) + _ + _
  have z := mul_nonneg (add_nonneg e_pos.le (mul_nonneg (by norm_num : (0:ℝ)≤2) e₃_pos.le))
    (excess0 t.near w)
  have y := mul_nonneg e₃_pos.le (over0 c.left c.w)
  by_cases d : sendMore a.toRole
  · by_cases u : Late.cherry t
    · simp only [d,u,Bool.and_self,ite_true];exact k
    · simp [u];linarith only [z,y]
  · simp [d];linarith only [z,y]
end Wire
end
end DD.Weave
