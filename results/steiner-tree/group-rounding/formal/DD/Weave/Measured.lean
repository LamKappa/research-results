import DD.Weave.Unary
import DD.Weave.Delay
namespace DD.Weave
open Tile Tile.Kind Price Early KSum Twig Finset Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {t : BTree V}
    {c : Site V} {z : V} {w L p : ℝ} {n : Note}

theorem angle_band {k : Kind} {n : Note} (h : onState k n) {x : ℝ} (nx : 0 ≤ x) :
    (Tile.low (token k n).panel:ℝ)*x ≤ n.angle*x ∧ n.angle*x ≤ (roof (token k n).panel:ℝ)*x :=
  ⟨mul_le_mul_of_nonneg_right h.2.2.1 nx,mul_le_mul_of_nonneg_right h.2.2.2 nx⟩

namespace Wire
variable (r : Wire A c z t w)
include r

theorem queue_kind :
    backlogOf c.tree = backlog c.left (face (Late.near t w) (slack t w)) (immediate c.tree)
      (Late.cherry t) := by rw [backlogOf,r.data,r.head.sort]

theorem flag (n : Note) (q : (unaryCase A p c t w n).j = C) :
    Late.cherry t := by
  change tag A p t = C at q
  by_contra k
  rw [major_tag _ _ r.inner k] at q
  split at q <;> contradiction

theorem special_length : 0 ≤ c.left ∧ Late.near t w ≤ 10/3*c.left :=
  ⟨r.head.x0,by linarith [r.ratio]⟩

theorem input (u : Legal A p c.tree c.w L n) :
    Tile.Signal.Measured (unaryCase A p c t w n) (ray c t w n) := by
  have t0 := add_nonneg r.head.x0 r.head.z0
  obtain ⟨a,b⟩ := angle_band u.within t0
  refine ⟨r.geom n,a,b,?_⟩
  intro _ tagZ
  change tag A p t = Z at tagZ
  have e : (unaryCase A p c t w n).way = pick (innerGap c t w) (Late.near t w) := by
    simp [unaryCase,tagZ]
  rw [e]
  exact Weave.within r.nonnegative (by unfold innerGap;linarith [r.ratio])

theorem test (u : Legal A p c.tree c.w L n) :
    Tile.Signal.Solo (unaryCase A p c t w n) (ray c t w n) (immediate c.tree) := by
  let x := c.left
  let y := face (Late.near t w) (slack t w)
  have condition := queue x y (immediate c.tree) (Late.cherry t)
  have gap (z : ¬ immediate c.tree) : (ray c t w n).g = 0 :=
    sub_eq_zero.mpr (r.shape.2.2.2 z)
  have inputOK := r.input u
  obtain ⟨_,_,wide,mid,spare,shut⟩ := u
  rw [r.queue_kind] at wide mid spare shut
  have n0 := r.head.x0
  refine ⟨inputOK,rfl,rfl,r.ratio,?_,?_,?_,?_,fun _ => gap,?_⟩
  · exact fun a => (condition.1 (wide a)).2
  · exact fun a => (condition.2.1 (mid a)).2
  · intro a
    change 5*y ≤ 2*x
    rcases condition.2.2.1 (spare a) with k|k
    · exact k.2
    · change 0 ≤ x at n0;linarith [k.2.2]
  · intro a
    obtain ⟨z,h⟩ := condition.2.2.2 (shut a)
    exact ⟨gap z,fun hc => h (r.flag n hc)⟩
  · intro b k
    change tag A p t = N at b
    change tag A p c.tree = N at k
    have j : (unaryCase A p c t w n).way = segment c t w := by simp [unaryCase,k,b]
    rw [j]
    have ad := below _ _ r.head.z0 (show 0 ≤ slack t w from le_max_left ..)
    exact ⟨ad.2.1.trans (min_le_left ..),ad.2.2.2⟩

end Wire
end
end DD.Weave
