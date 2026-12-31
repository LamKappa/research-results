import DD.Weave.Deferred
import DD.Weave.Wallet
namespace DD.Weave
open KSum Twig Late Early Price Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c y : Site V} {z u : V} {t : BTree V} {w d : ℝ}

namespace Wire
theorem keeper (k : Wire A y u t w) (ch : Late.cherry t) (a : ℝ) :
    min y.left t.near ≤ floorLeaf y.tree a := by
  have p := k.head.xy
  rcases k.lone with ⟨i,j,b⟩|⟨j,i,b⟩
  · have q : y.left = y.a := by simp [Site.left,i,BTree.near]
    rw [Site.tree,i,j,floorLeaf,floorLeaf,floor_pair ch,q]
  · have q : y.left ≤ y.b := by simpa [Site.right,j,BTree.near] using p
    rw [Site.tree,i,j,floorLeaf,floorLeaf,floor_pair ch,min_comm t.near]
    exact min_le_min q le_rfl

theorem two_rights (h : Wire A c z y.tree y.w) (k : Wire A y u t w)
    (ch : Late.cherry t) :
    let K := reachCost c.left y.w (min y.left t.near)
    e*K + e₃*max 0 (K-w) ≤ Late.bulk A c.tree 3 + debt A c z y.tree y.w +
      spare A y u t w := by
  intro K
  have lim : K ≤ max 0 (delay c y.tree y.w) := by
    rw [h.stronger k.at_zero];exact cost_backup _ _ (k.keeper ch _)
  exact (add_le_add (mul_le_mul_of_nonneg_left lim e_pos.le)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right lim _))
      e₃_pos.le)).trans (h.defer k ch)

theorem paired_payment (h : Wire A c z t w) (ch : Late.cherry t) :
    let K := max (ordinary c.left w) (min c.left (slack t w))
    (e+e₃)*K ≤ Late.bulk A c.tree 3 + debt A c z t w + carryFee A t := by
  intro K
  change (e+e₃)*max (ordinary c.left w) (min c.left (slack t w)) ≤ _
  rw [←h.at_cherry ch]
  exact (h.into_pair ch le_rfl le_rfl).trans
    (add_le_add (add_le_add (crop_le h.head.part (by decide : 1≤3)
      (by decide) _) le_rfl) le_rfl)

theorem paid_delay (h : Wire A c z t w) :
    e*max 0 (c.left-w-distance t) ≤
      Late.part A c.tree 3 (max 0 (c.left-w)) + debt A c z t w := by
  exact h.relay2 h.floor_space ((sub_le_self _ (distance_nn h.child.legal)).trans (le_max_right ..))

theorem regular (h : Wire A c z t w) :
    e*ordinary c.left w ≤ Late.bulk A c.tree 3 + debt A c z t w + e*distance t := by
  have r := h.paid_delay.trans (add_le_add (crop_le h.head.part
    (by decide : 1≤3) (by decide) _) le_rfl)
  have le : ordinary c.left w ≤ max 0 (c.left-w-distance t)+distance t :=
    max_le (add_nonneg (le_max_left ..) (distance_nn h.child.legal))
      (by linarith [le_max_right 0 (c.left-w-distance t)])
  linarith only [r,mul_le_mul_of_nonneg_left le e_pos.le]

theorem high_receipt (h : Wire A c z t w) :
    e*min (13/20*c.rho)
      (if Late.cherry t then max (ordinary c.left w) (min c.left (slack t w))
        else ordinary c.left w)
    ≤ Late.request A c.tree c.w + debt A c z t w + e*distance t := by
  have bound := h.back (13/20*slack c.tree c.w)
  have top : 0 ≤ c.rho := sub_nonneg.mpr (min_le_right ..)
  have cut : 0 ≤ (13/20)*c.rho := mul_nonneg (by norm_num) top
  have q := distance_nn h.child.legal
  have eq : max 0 (min (13/20*slack c.tree c.w) (delay c t w)) =
      min (13/20*c.rho) (max 0 (delay c t w)) := by
    rw [h.head.r_eq,max_min_distrib_left,max_eq_right cut]
  rw [eq] at bound
  rw [Late.request]
  split
  · rename_i ch
    rw [←h.at_cherry ch]
    exact bound.trans (le_add_of_nonneg_right (mul_nonneg e_pos.le q))
  · have lower := h.floor_space
    have le : ordinary c.left w ≤ max 0 (delay c t w)+distance t :=
      max_le (add_nonneg (le_max_left ..) q) (by linarith [le_max_right 0 (delay c t w)])
    have crop : min (13/20*c.rho) (ordinary c.left w) ≤
        min (13/20*c.rho) (max 0 (delay c t w))+distance t := by
      rw [←min_add_add_right];exact min_le_min (le_add_of_nonneg_right q) le
    linarith only [bound,mul_le_mul_of_nonneg_left crop e_pos.le]
end Wire
end
end DD.Weave
