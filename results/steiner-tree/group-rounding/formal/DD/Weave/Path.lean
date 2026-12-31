import DD.Weave.Send
import DD.Late.Insert
import DD.Late.Rent
/-! Downward opportunities along the path receiving a one-leaf request.
The profile uses all accessible sites. A restriction on its height is
introduced before, not after, the two-directional split. -/
namespace DD.Weave
open Clock Budget Early KSum Price Twig Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
   {c : Site V} {z : V} {t : BTree V} {w l : ℝ}

structure Wire (A : World V ι) (c : Site V) (z : V) (t : BTree V) (w : ℝ) : Prop where
  head : c.OK A
  lone : Sole c z t w
  inner : Inner t

namespace Wire
open Late
variable (h : Wire A c z t w)
include h

theorem child : A.Region t := (h.lone.child h.head).1
theorem length : 0 ≤ w := (h.lone.child h.head).2
theorem home : z ∈ A.U := by
  rcases h.lone with ⟨u,_,_⟩|⟨u,_,_⟩
  · simpa [u,BTree.rep] using h.head.part.left.rep
  · simpa [u,BTree.rep] using h.head.part.right.rep
theorem close : c.left ≤ w+t.near := by
  rcases h.lone with ⟨_,e,d⟩|⟨_,e,d⟩
  · rw [←e,←d];exact h.head.xy
  · rw [←e,←d];exact le_rfl
theorem offset : 0 ≤ slide t w c.left := slide_nn h.inner h.child.legal h.close

omit h [DecidableEq V] in
theorem adjust (v : V) (t : BTree V) (inn : Inner t) (w h : ℝ) :
    Late.step t (.tip v) w h = DD.reduced w (floorLeaf t w) h := by
  rw [Late.step,ite_eq_left ((Late.inner_iff _).mpr inn)];rfl

theorem reaches (hl : l ≤ c.left) :
    insert z (Late.sites t (l+slide t w c.left)) ⊆ Late.sites c.tree l := by
  have e := h.head.sort
  have t0 := h.inner
  have wt := h.length
  have ht := h.child.legal
  rw [Late.sites,Late.sites,e,Site.tree,Late.reach]
  have d : t.near - (l+slide t w c.left) =
      c.left-l-DD.reduced w (floorLeaf t w) c.left := by unfold slide;ring
  rw [d]
  rcases h.lone with ⟨u,i,b⟩|⟨u,i,a⟩
  · have z0 : c.a = c.left := by simp [Site.left,u,BTree.near]
    rw [u,i,b,adjust _ _ t0,z0]
    have s : Late.step (.tip z) t c.left w = 0 := rfl
    rw [s,sub_zero,Late.reach,ite_eq_left (sub_nonneg.mpr hl),singleton_union]
  · have z0 : c.left = w+t.near := by rw [Site.left,i,a]
    have ge : c.left ≤ c.b := by
      have t := h.head.xy
      simpa only [Site.right,u,BTree.near,add_zero] using t
    have x := floor_near t ht wt
    have same (b) (hb : c.left ≤ b) : DD.reduced w (floorLeaf t w) b = w := by
      rw [DD.reduced,max_eq_left (by linarith),min_eq_right wt,sub_zero]
    rw [u,i,a,adjust _ _ t0,same _ ge,same _ le_rfl]
    have s : Late.step (.tip z) t c.b w = 0 := rfl
    rw [s,sub_zero,Late.reach,ite_eq_left (sub_nonneg.mpr hl),union_comm,singleton_union]

omit h in
theorem visit (hl : l ≤ Late.space t-slide t w c.left) :
    (Late.sites t (l+slide t w c.left)).Nonempty := (Late.attended ..).mpr
      ((le_sub_iff_add_le).mp hl)

theorem space_le : Late.space t-slide t w c.left ≤ c.left := by
  have x := (Late.space_bounds h.child.legal).2
  have y := slide_bound t w c.left
  linarith

theorem follows (hl : l ≤ Late.space t-slide t w c.left) :
    e ≤ Late.extra A c.tree 2 l + Late.borrow A 0 (Late.next t) z t (slide t w c.left) l := by
  have n : 1 ≤ Late.next t := by rcases Late.eligible_next t with q|q <;> omega
  have step := Late.more_step n (by decide : 1+1 ≤ 2) h.home
    (h.reaches (hl.trans h.space_le)) (visit hl) 0
  rw [show (0+1:ℕ)=1 from rfl,pv_p1] at step
  exact (le_add_of_nonneg_right (Late.more_nn (by decide) 1 (Late.spots h.child _))).trans step

theorem extends2 (hl : l ≤ Late.space t-slide t w c.left) :
    e + Late.more A 1 2 (Late.sites t (l+slide t w c.left)) ≤
    Late.extra A c.tree 3 l + Late.borrow A 0 (Late.next t) z t (slide t w c.left) l := by
  have n : 2 ≤ Late.next t := by rcases Late.eligible_next t with q|q <;> omega
  have g := Late.more_step n (by decide : 2+1 ≤ 3) h.home
    (h.reaches (hl.trans h.space_le)) (visit hl) 0
  rw [show (0+1:ℕ)=1 from rfl,pv_p1] at g
  exact g
end Wire
end
end DD.Weave
