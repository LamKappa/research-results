import DD.Early.Opening
import DD.Early.Trigger
/-! Exact lower- and upper-threshold conventions for the opening layers.
No assumption that triggers from two different branches are independent. -/
namespace DD.Early
open KSum Finset Price Twig Clock Budget
noncomputable section
variable {V ι : Type} [DecidableEq V]

def heightAfter : BTree V → ℝ → ℝ
  | .tip _, _ => 0
  | .fork v i a j b, w => (Site.mk v i a j b w).U

omit [DecidableEq V] in
theorem height_nn (t : BTree V) (w : ℝ) : 0 ≤ heightAfter t w := by
  cases t
  · exact le_rfl
  · exact le_max_left ..

theorem inactive_bound (t : BTree V) (w) (S : Finset V) :
    reduced t w S ≤ heightAfter t w := by
  cases t with
  | tip => exact le_rfl
  | fork v i a j b => exact (Site.mk v i a j b w).small _

theorem free {A : World V ι} {t : BTree V} {w} (h : A.Region t) (hw : 0 ≤ w)
    {S} (a : trigger t ∉ S) : Y t w S ≤ heightAfter t w := by
  rw [low_branch h hw S (show hit t S = 0 from ite_eq_right a)]
  exact inactive_bound ..

theorem locked {A : World V ι} {t : BTree V} {w} (h : A.Region t) (hw : 0 ≤ w)
    {S} (a : trigger t ∈ S) : Y t w S = slack t w :=
  clipped h hw S (ite_eq_left a)

namespace Site
variable {c : Site V} {A : World V ι} {l : ℝ}
theorem opens_eq (h : l ≤ c.k) (S) :
    c.opens l S = (if Y c.i c.a S + Y c.j c.b S < l then 1 else 0) := by
  simp only [opens,limited,min_lt_iff,h.not_gt,false_or];rfl

namespace OK
variable (h : c.OK A)
include h
theorem k_i : c.u ≤ c.k := by
  rw [k_eq (c:=c) 0]
  exact (h.gen 0).uk

theorem k_j : min c.left c.v' ≤ c.k := by
  rw [k_eq (c:=c) 0]
  exact (h.gen 0).vk

theorem overlap_range :
    0 ≤ c.o ∧ c.o ≤ c.u ∧ c.o ≤ c.v' ∧ c.o ≤ c.d ∧ c.o ≤ c.u+c.v'-c.d := by
  have e : c.o = (c.nominal 0).o := by
    have k : c.d = (c.nominal 0).d := congrArg (fun q => min q c.z) (k_eq (c:=c) 0)
    unfold o Tile.Geo.o;rw [k];rfl
  have a := e.trans (Tile.Geo.Legal.o_id _)
  have d : c.d = (c.nominal 0).d := congrArg (fun q => min q c.z) (k_eq (c:=c) 0)
  exact ⟨(h.gen 0).o0.trans_eq e.symm,
    (a.trans_le (min_le_left ..)).trans (min_le_left ..),
    (a.trans_le (min_le_left ..)).trans (min_le_right ..),
    ((a.trans_le (min_le_right ..)).trans (min_le_left ..)).trans_eq d.symm,
    ((a.trans_le (min_le_right ..)).trans (min_le_right ..)).trans_eq
      (congrArg (fun d => c.u+c.v'-d) d.symm)⟩

theorem left_only (low : heightAfter c.i c.a+c.v' < l) (hi : l ≤ min c.z c.u) :
    c.opens l = clear {trigger c.i} := by
  funext S
  have a := hi.trans (min_le_right ..)
  rw [opens_eq (a.trans h.k_i)]
  have e := h.part.legal.2.1
  have n := carry_range S h.part.right.sorted h.part.right.legal h.part.legal.2.2.2
  have z : 0 ≤ Y c.j c.b S := n.1
  have f : Y c.j c.b S ≤ c.v' := n.2
  by_cases k : trigger c.i ∈ S
  · have y : Y c.i c.a S = c.u := locked h.part.left e k
    rw [ite_eq_right (by linarith : ¬Y c.i c.a S + Y c.j c.b S < l)]
    simp [clear,k]
  · have y := free h.part.left e k
    rw [ite_eq_left (by linarith : Y c.i c.a S + Y c.j c.b S < l)]
    simp [clear,k]

theorem right_only (low : c.u+heightAfter c.j c.b < l) (hi : l ≤ min c.z c.v') :
    c.opens l = clear {trigger c.j} := by
  funext S
  have x := (hi.trans (min_le_left ..)).trans (show c.z ≤ c.left from min_le_right ..)
  have a := hi.trans (min_le_right ..)
  rw [opens_eq ((le_min x a).trans h.k_j)]
  have e := h.part.legal.2.2.2
  have n := carry_range S h.part.left.sorted h.part.left.legal h.part.legal.2.1
  have z : 0 ≤ Y c.i c.a S := n.1
  have f : Y c.i c.a S ≤ c.u := n.2
  by_cases k : trigger c.j ∈ S
  · have y : Y c.j c.b S = c.v' := locked h.part.right e k
    rw [ite_eq_right (by linarith : ¬Y c.i c.a S + Y c.j c.b S < l)]
    simp [clear,k]
  · have y := free h.part.right e k
    rw [ite_eq_left (by linarith : Y c.i c.a S + Y c.j c.b S < l)]
    simp [clear,k]

theorem open_pair (low : heightAfter c.i c.a + heightAfter c.j c.b < l)
    (hi : l ≤ c.o) :
    c.opens l = clear {trigger c.i,trigger c.j} := by
  obtain ⟨_,a,b,d,_⟩ := h.overlap_range
  funext S
  rw [opens_eq ((hi.trans d).trans (min_le_left ..))]
  have n : 0 ≤ Y c.i c.a S := (carry_range S h.part.left.sorted h.part.left.legal
    h.part.legal.2.1).1
  have m : 0 ≤ Y c.j c.b S := (carry_range S h.part.right.sorted h.part.right.legal
    h.part.legal.2.2.2).1
  by_cases k : trigger c.i ∈ S
  · have z : Y c.i c.a S = c.u := locked h.part.left h.part.legal.2.1 k
    rw [ite_eq_right (by linarith : ¬Y c.i c.a S + Y c.j c.b S < l)]
    simp [clear,k]
  by_cases r : trigger c.j ∈ S
  · have z : Y c.j c.b S = c.v' := locked h.part.right h.part.legal.2.2.2 r
    rw [ite_eq_right (by linarith : ¬Y c.i c.a S + Y c.j c.b S < l)]
    simp [clear,k,r]
  have x := free h.part.left h.part.legal.2.1 k
  have y := free h.part.right h.part.legal.2.2.2 r
  rw [ite_eq_left (by linarith : Y c.i c.a S + Y c.j c.b S < l)]
  simp [clear,k,r]
end OK
end Site
end
end DD.Early
