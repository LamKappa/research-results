import DD.Weave.Choose
import DD.Weave.Shared
import DD.Weave.Base
import DD.Weave.Slot

namespace DD.Weave
open Price Tile Tile.Kind KSum Early Budget Twig Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {t : BTree V} {c : Site V} {w g : ℝ}

structure Prong (A : World V ι) (c : Site V) (t : BTree V) (w g : ℝ) : Prop where
  root : Twins A c
  child : A.Region t
  inside : Inner t
  w0 : 0 ≤ w
  g0 : 0 ≤ g
  eq : Late.near t w = c.left+g
  reaches : ∀ l, Late.sites t (l+g) ⊆ Late.sites c.tree l
  closest : Late.distance c.tree ≤ w + Late.distance t
  promoted : Late.cherry t → receives c t (c.left-w)

namespace Twins
variable (m : Twins A c)
include m
theorem depth : Late.distance c.tree =
    min (c.a+Late.distance c.i) (c.b+Late.distance c.j) := by
  rw [Site.tree,Late.distance]
  simp [Late.step,m.first,m.second]

theorem l : Prong A c c.i c.a 0 := by
  refine ⟨m,m.head.part.left,m.i,m.head.part.legal.2.1,le_rfl,(add_zero _).symm,
    ?_,m.depth.trans_le (min_le_left ..),left_reach m.head⟩
  have e : Late.trans c.i c.j c.a c.b = 0 := by
    rw [Late.trans,Late.step,ite_eq_left m.first,ite_eq_left m.second,min_eq_left (show Late.near c.i c.a ≤ Late.near c.j c.b from m.head.xy),
       Late.near,add_comm c.i.near,sub_self]
  intro u
  rw [←e];exact Late.share_left ..
theorem r : Prong A c c.j c.b c.g := by
  refine ⟨m,m.head.part.right,m.j,m.head.part.legal.2.2.2,sub_nonneg.mpr m.head.xy,
    ?_,?_,m.depth.trans_le (min_le_right ..),right_reach m.head⟩
  · change c.right = c.left+(c.right-c.left);ring
  have e : Late.trans c.j c.i c.b c.a = c.g := by
    rw [Late.trans,Late.step,ite_eq_left m.second,ite_eq_left m.first,min_eq_right (show Late.near c.i c.a ≤ Late.near c.j c.b from m.head.xy),
       add_comm c.j.near];rfl
  intro u
  rw [←e];exact Late.share_right ..

theorem next : Late.next c.tree = 4 := by rw [Site.tree,Late.next,m.first,m.second];rfl

theorem none : retained A c.tree c.w = 0 := by
  rw [current,m.noinfo]
  exact ite_eq_right m.not_cherry

end Twins

namespace Prong
variable (h : Prong A c t w g)
include h

theorem closest_fee (r : Role) :
    r.rate*Late.distance c.tree ≤
      r.rate*face (Late.near t w) (slack t w) + D*excess t.near w +
      r.rate*Late.distance t := by
  have eq := (arm_eq t w).1
  have f := mul_le_mul_of_nonneg_left h.closest (Slot.rate_max r).1
  rw [eq] at f
  linarith only [f,mul_le_mul_of_nonneg_right (Slot.rate_max r).2 (excess0 t.near w)]

theorem delay : t.near = c.left-w+g := by
  have l := h.eq;rw [Late.near] at l;linarith

theorem travel {k : ℕ} (k3 : 3 ≤ k) (k4 : k ≤ 4) :
    Late.bulk A t 3 - (e+e₃)*g ≤ Late.bulk A c.tree k :=
  Late.travel h.root.head.part k3 k4 h.child h.g0 h.reaches

theorem equals (u : Late.cherry t) {k : ℕ} (k2 : 2 ≤ k) (k4 : k ≤ 4)
    {f v : ℝ} (fn : 0 ≤ f) (vn : 0 ≤ v) (l : v ≤ max 0 (c.left-w))
    (bonus : ∀ d, 0 < d → d ≤ v → e+f ≤ Late.extra A c.tree k d) :
    e*t.near+f*v ≤ Late.bulk A c.tree k + carryFee A t + e*g :=
  reach_credit h.root.head h.child u k2 k4 (h.promoted u)
    fn vn l bonus (by linarith only [h.g0,h.delay]) h.delay.le

theorem reach (u : Late.cherry t) {k : ℕ} (k2 : 2 ≤ k) (k4 : k ≤ 4) :
    e*t.near ≤ Late.bulk A c.tree k + carryFee A t + e*g := by
  simpa using h.equals u k2 k4 (f:=0) (v:=0) le_rfl le_rfl (le_max_left ..)
    (fun _ a b => (a.not_ge b).elim)
end Prong
end
end DD.Weave
