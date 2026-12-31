import DD.Weave.Base
import DD.Weave.Twice
import DD.Weave.Cash
namespace DD.Weave
open Price KSum Early Twig Tile Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c y : Site V} {t : BTree V} {w : ℝ} {z : V}

theorem as_wire (h : A.Region t) (hw : 0 ≤ w) {r : Post V} (d : info t = some r) :
    ∃ c : Site V, t = c.tree ∧ w = c.w ∧ Wire A c r.source r.arm r.w := by
  cases t with
  | tip => cases d
  | fork v i a j b =>
    refine ⟨⟨v,i,a,j,b,w⟩,rfl,rfl,?_⟩
    cases i <;> cases j <;> simp [info] at d
    all_goals subst r;first | exact ⟨⟨h,hw⟩,.inl ⟨rfl,rfl,rfl⟩,trivial⟩ | exact ⟨⟨h,hw⟩,.inr ⟨rfl,rfl,rfl⟩,trivial⟩

namespace Wire
variable (h : Wire A c z t w)
include h

theorem full_double :
    e*ordinary c.left w + present t w (innerGap c t w) ≤
      Late.bulk A c.tree 3 + debt A c z t w + e*Late.distance t + retained A t w := by
  have any := h.regular.trans (le_add_of_nonneg_right (retained_nonneg h.child w))
  rw [present]
  cases g : info t with
  | none => exact le_trans (le_of_eq (add_zero _)) any
  | some r =>
    dsimp only
    split
    · rename_i ch
      obtain ⟨y,e1,e2,k⟩ := as_wire h.child h.length g
      have q : Late.near t w - innerGap c t w = c.left := by rw [innerGap];ring
      rw [q,e1,e2,solo_fee k,k.at_zero,mul_zero,add_zero,k.head.sort]
      have s := h
      rw [e1,e2] at s
      have u := s.two_rights k ch
      dsimp only [reachCost] at u
      rw [ordinary]
      linarith only [u]
    · exact le_trans (le_of_eq (add_zero _)) any

theorem cap_cherry (ch : Late.cherry t) :
    (e+e₃)*ordinary c.left w ≤
      Late.part A c.tree 3 (ordinary c.left w) + debt A c z t w + retained A t w := by
  rw [pair_ret ch]
  have q := h.floor_space
  rw [Late.zero_first ch,sub_zero] at q
  exact h.into_pair ch q (le_max_right ..)

theorem cap_single :
    e*ordinary c.left w ≤
      Late.part A c.tree 3 (ordinary c.left w) + debt A c z t w + e*Late.distance t := by
  have q := h.paid_delay
  have le : ordinary c.left w ≤ max 0 (c.left-w-Late.distance t)+Late.distance t :=
    max_le (add_nonneg (le_max_left ..) (Late.distance_nn h.child.legal))
      (by linarith [le_max_right 0 (c.left-w-Late.distance t)])
  change _ ≤ Late.part A c.tree 3 (ordinary c.left w) + _ at q
  linarith only [q,mul_le_mul_of_nonneg_left le e_pos.le]

theorem simple : Late.next c.tree = 3 := by
  rcases h.lone with ⟨a,_,_⟩|⟨a,_,_⟩ <;>
    rw [Site.tree,Late.next,a] <;> simp [Late.inner]

theorem crop : doorstep c.tree = ordinary c.left w := by
  rw [doorstep,h.data,h.head.sort];rfl

end Wire
end
end DD.Weave
