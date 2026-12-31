import DD.Weave.Prong
import DD.Weave.Cash
namespace DD.Weave
open Price Tile KSum Early Budget Twig Finset Late
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {t : BTree V} {c : Site V} {w g : ℝ}

theorem carry_ok (m : A.Region t) (u : Late.cherry t) : 0 ≤ carryFee A t :=
  mul_nonneg (full_cherry m u).1 (BTree.near_nonneg _ m.legal)

namespace Prong
variable (h : Prong A c t w g)
include h

theorem cherry_cut (u : Late.cherry t) {l : ℝ} (nn : 0 ≤ l) :
    e*min l (ordinary c.left w) ≤ part A c.tree 2 l + carryFee A t := by
  let v := min l (ordinary c.left w)
  have z : 0 ≤ v := le_min nn (le_max_left ..)
  have x : v ≤ t.near := (min_le_right ..).trans
    (max_le (t.near_nonneg h.child.legal) (by linarith only [h.delay,h.g0]))
  let d := e-A.hold t.rep (trigger t)
  have p := h.child.sub (hits t)
  have e1 := full_pair h.child.rep p
  have nz : 0 ≤ d := by
    unfold d;rw [←cash_pair h.child.rep p (by decide : 2≤2)]
    exact more_nn (by decide) 0 (show ({t.rep,trigger t}:Finset V) ⊆ A.U by
      simp [insert_subset_iff,h.child.rep,p])
  have claim : width (fun a => d*upto v a) ≤ part A c.tree 2 l := by
    have k := safe_two h.root.head.part
    refine ((Budget.Bound.bar v).scale nz).compare (k.cut l) ?_
    intro a ha
    rw [upto]
    split
    · rename_i b
      have wx := (le_min_iff.mp b).2
      have ax : a ≤ c.left-w := (le_max_iff.mp wx).resolve_left ha.not_ge
      rw [Simple.strip,ite_eq_left (le_min_iff.mp b).1,mul_one]
      exact double_reach h.child u (h.promoted u a ha ax) (spots h.root.head.part a) (by decide)
    · rw [mul_zero];exact (k.cut l).nonneg ha
  rw [Lin.mul,paid_upto z] at claim
  have e2 := (mul_le_mul_of_nonneg_left x e1.1).trans
    (mul_le_mul_of_nonneg_right e1.2.1 (t.near_nonneg h.child.legal))
  change e*v ≤ _
  unfold d at claim
  rw [carryFee];linarith only [claim,e2]

theorem high_c (u : Late.cherry t) :
    e * min (13/20*c.rho) (ordinary c.left (face (Late.near t w) (slack t w))) ≤
      request A c.tree c.w + carryFee A t + e*excess t.near w := by
  have l : 0 ≤ (13/20)*c.rho :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (min_le_right ..))
  have b := h.cherry_cut u l
  rw [request,h.root.head.r_eq]
  have v := excess0 t.near w
  have cmp : min (13/20*c.rho) (ordinary c.left (face (Late.near t w) (slack t w))) ≤
      min (13/20*c.rho) (ordinary c.left w)+excess t.near w := by
    rw [←min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right v) (decrease v (arm_eq t w).1.le)
  linarith only [b,mul_le_mul_of_nonneg_left cmp e_pos.le]
end Prong
end
end DD.Weave
