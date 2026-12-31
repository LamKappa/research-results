import DD.EarlyTree
import DD.Budget.Region
import DD.Tile.Core
/-! Geometry and mark events at an early fork. The representatives use
the given order, including when the nearest direct leaf is on a tie. -/
namespace DD.Early
open Twig KSum Finset Budget
noncomputable section
variable {V ι : Type}

def trigger : BTree V → V
  | .tip v => v
  | .fork _ _ _ j _ => j.rep

structure Site (V : Type) where
  v : V
  i : BTree V
  a : ℝ
  j : BTree V
  b : ℝ
  w : ℝ

namespace Site
variable (c : Site V)
def tree := BTree.fork c.v c.i c.a c.j c.b
def left := c.a + c.i.near
def right := c.b + c.j.near
def g := c.right-c.left
def z := min c.w c.left
def u := slack c.i c.a
def v' := slack c.j c.b
def k := cap c.left c.u c.v' c.i.near c.j.near
def d := min c.k c.z
def U := max 0 (c.k-c.z)
def V' := max 0 (min c.k (max c.u c.v')-c.z)
def o := min c.u c.d+min c.v' c.d-c.d
def rho := c.left-c.z
def nominal (G : ℝ) : Tile.Geo := ⟨c.left,c.right,c.z,c.u,c.v',G⟩

variable [DecidableEq V]
def first := c.i.rep
def second := c.j.rep
def sumY (S : Finset V) := (quote S c.i c.a).carry + (quote S c.j c.b).carry
def limited (S : Finset V) := min c.k (c.sumY S)
def spendAt (S : Finset V) := spend (c.first ∉ S) c.w
  (signal (c.second ∉ S) c.left c.u c.v' c.i.near c.j.near
    (quote S c.i c.a).carry (quote S c.j c.b).carry)
def openDrop (S : Finset V) := c.z - min c.z (c.limited S)
def after (S : Finset V) := max 0 (c.limited S-c.z)

structure OK (a : World V ι) : Prop where
  part : a.Region c.tree
  w0 : 0 ≤ c.w

namespace OK
variable {c : Site V} {a : World V ι} (h : c.OK a)
include h

theorem x0 : 0 ≤ c.left := add_nonneg h.part.legal.2.1 (c.i.near_nonneg h.part.left.legal)
theorem y0 : 0 ≤ c.right :=
  add_nonneg h.part.legal.2.2.2 (c.j.near_nonneg h.part.right.legal)
theorem xy : c.left ≤ c.right := h.part.sorted.2.2.1
theorem z0 : 0 ≤ c.z := le_min h.w0 h.x0
theorem sort : c.tree.near = c.left := near_first h.part.sorted
theorem rep : c.tree.rep = c.first := rep_first h.part.sorted
theorem r_eq : slack c.tree c.w = c.rho := by
  rw [slack,h.sort,rho,z,remain,← max_sub_sub_left,sub_self,max_comm]

theorem ux : c.u ≤ c.left := by
  have e := h.part.legal.2.1
  exact max_le h.x0 (by unfold left;linarith)
theorem vy : c.v' ≤ c.right := by
  have e := h.part.legal.2.2.2
  exact max_le h.y0 (by unfold right;linarith)
theorem gen (q : ℝ) : (c.nominal q).Legal :=
  ⟨h.z0,min_le_right ..,h.xy,le_max_left ..,h.ux,le_max_left ..,h.vy⟩

theorem k0 : 0 ≤ c.k := by
  exact le_min h.x0 (le_min (add_nonneg (le_max_left ..) (le_max_left ..))
    ((le_max_left ..).trans ((le_max_left ..).trans (le_max_left ..))))

omit [DecidableEq V] h in
theorem k_eq (q : ℝ) : c.k = (c.nominal q).k := by
  have left (t : BTree V) (w : ℝ) :
      slack t w = 0 ∨ t.near = w+t.near-(w+t.near-slack t w)/2 := by
    rcases le_total t.near w with s|s
    · left;rw [slack,remain,max_eq_left (sub_nonpos.mpr s)]
    · right;rw [slack,remain,max_eq_right (sub_nonneg.mpr s)];ring
  have e : c.i.near = (c.nominal q).G ∨ c.u=0 := by
    rcases left c.i c.a with r|r
    · exact Or.inr r
    · exact Or.inl r
  have f : c.j.near = (c.nominal q).H ∨ c.v'=0 := by
    rcases left c.j c.b with r|r
    · exact Or.inr r
    · exact Or.inl r
  change cap c.left c.u c.v' c.i.near c.j.near =
    cap c.left c.u c.v' (c.nominal q).G (c.nominal q).H
  rcases e with r|r
  · rcases f with l|l
    · rw [r,l]
    · rw [l,cap,cap,add_zero,min_eq_left ((le_max_left ..).trans (le_max_left ..)),
        min_eq_left ((le_max_left ..).trans (le_max_left ..))]
  · rw [r,cap,cap,zero_add,min_eq_left ((le_max_right ..).trans (le_max_left ..)),
      min_eq_left ((le_max_right ..).trans (le_max_left ..))]

theorem limited_range (S) : 0 ≤ c.limited S ∧ c.limited S ≤ c.k :=
  ⟨le_min h.k0 (add_nonneg (carry_range S h.part.left.sorted h.part.left.legal
    h.part.legal.2.1).1 (carry_range S h.part.right.sorted h.part.right.legal
      h.part.legal.2.2.2).1),min_le_left ..⟩
end OK

theorem rise : Monotone c.sumY := fun _ _ l =>
  add_le_add (carry_mono l _ _) (carry_mono l _ _)
theorem afterMono : Monotone c.after := fun _ _ l =>
  max_le_max le_rfl (by
    have z := min_le_min (le_refl c.k) (c.rise l)
    unfold limited;linarith)
theorem openMono : Antitone c.openDrop := fun _ _ l =>
  sub_le_sub_left (min_le_min le_rfl (min_le_min le_rfl (c.rise l))) _

end Site
end
end DD.Early
