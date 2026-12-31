import DD.Early.Partition
import DD.Early.Single
/-! Treat either orientation of the parent of a one-leaf descent. -/
namespace DD.Early
open Finset KSum Clock Price Budget Twig
noncomputable section
variable {V ι : Type}

def Sole (c : Site V) (v : V) (t : BTree V) (w : ℝ) :=
  (c.i = .tip v ∧ c.j = t ∧ c.b = w) ∨ (c.j = .tip v ∧ c.i = t ∧ c.a = w)

def windowWidth (c : Site V) (t : BTree V) (w : ℝ) :=
  max 0 (min c.z (slack t w) - heightAfter t w)

variable [DecidableEq V]
def windowPay (A : World V ι) (c : Site V) (t : BTree V) (w : ℝ) :=
  1/100*c.noise A (trigger t)*windowWidth c t w

namespace Sole
variable {A : World V ι} {c : Site V} {v : V} {t : BTree V} {w D l : ℝ}
variable (s : Sole c v t w)
include s

theorem sub : labels t ⊆ labels c.tree := by
  rw [Site.tree,labels_fork]
  rcases s with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · exact subset_union_right
  · exact subset_union_left

theorem tr : trigger t ∈ labels c.tree := s.sub (hits _)

theorem child (h : c.OK A) : A.Region t ∧ 0 ≤ w := by
  rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · exact ⟨h.part.right,h.part.legal.2.2.2⟩
  · exact ⟨h.part.left,h.part.legal.2.1⟩

theorem root_eq (h : c.OK A) :
    c.d = min c.z (slack t w) := by
  have z : c.d ≤ c.k := min_le_left ..
  have r : c.z ≤ c.left := min_le_right ..
  have a := h.part.legal.2.1
  have b := h.part.legal.2.2.2
  rcases s with ⟨i,rfl,rfl⟩|⟨j,rfl,rfl⟩
  · have u : c.u = 0 := by simp [Site.u,i,slack,BTree.near,remain,neg_nonpos.mpr a]
    have k : c.k ≤ c.u+c.v' := (min_le_right ..).trans (min_le_left ..)
    exact le_antisymm (le_min (min_le_right ..) (by change c.d ≤ c.v';linarith))
      (le_min ((min_le_min r le_rfl).trans h.k_j) (min_le_left ..))
  · have u : c.v' = 0 := by simp [Site.v',j,slack,BTree.near,remain,neg_nonpos.mpr b]
    have k : c.k ≤ c.u+c.v' := (min_le_right ..).trans (min_le_left ..)
    exact le_antisymm (le_min (min_le_right ..) (by change c.d ≤ c.u;linarith))
      (le_min ((min_le_right ..).trans h.k_i) (min_le_left ..))

theorem enroll (h : c.OK A) (hi : c.d ≤ D) :
    allot A 1 t w D ≤ Budget.early (c.pressure A) := by
  rcases s with ⟨i,rfl,rfl⟩|⟨j,rfl,rfl⟩
  · apply h.one_on_right _ hi
    simp [Site.u,i,slack,BTree.near,remain,neg_nonpos.mpr h.part.legal.2.1]
  · apply h.one_on_left _ hi
    simp [Site.v',j,slack,BTree.near,remain,neg_nonpos.mpr h.part.legal.2.2.2]

theorem open_eq (hl : l ≤ c.d) (S) :
    c.opens l S = if Y t w S < l then 1 else 0 := by
  rw [Site.opens_eq (hl.trans (min_le_left ..))]
  rcases s with ⟨i,rfl,rfl⟩|⟨j,rfl,rfl⟩
  · simp [i,Y,quote];rfl
  · simp [j,Y,quote];rfl

theorem high_face (h : c.OK A) (hl : heightAfter t w < l) (hh : l ≤ c.d) :
    c.opens l = clear {trigger t} := by
  funext S
  rw [s.open_eq hh]
  obtain ⟨a,b⟩ := s.child h
  by_cases k : trigger t ∈ S
  · have y := locked a b k
    rw [s.root_eq h] at hh
    rw [y,ite_eq_right (hh.trans (min_le_right ..)).not_gt];simp [clear,k]
  · rw [ite_eq_left ((free a b k).trans_lt hl)];simp [clear,k]

theorem triple_band (h : c.OK A) :
    c.common A*c.z + c.threeExtra A (trigger t)*windowWidth c t w ≤
      Budget.early (c.opening A) := by
  let y : ℝ → ℝ := fun r =>
    c.common A * upto c.z r + c.threeExtra A (trigger t)*slab (heightAfter t w) c.d r
  have covered : width y ≤ Budget.early (c.opening A) := by
    refine h.open_lower ?_ ?_ ?_
    · intro z _
      exact add_nonneg (mul_nonneg (Site.OK.base_nn ..) (upto_nonneg ..))
        (mul_nonneg (h.three_nn s.tr) (by rw [slab];split <;> norm_num))
    · intro z pos le
      dsimp only [y]
      rw [upto,ite_eq_left le,mul_one,slab]
      split
      · rename_i i
        rw [mul_one,Site.ticket,s.high_face h i.1 i.2];exact h.three_value s.tr
      · rw [mul_zero,add_zero];exact h.enough pos
    · intro z le
      have e : c.d < z := (min_le_right ..).trans_lt le
      simp [y,upto,slab,e.not_ge,le.not_ge]
  dsimp only [y] at covered
  rw [Lin.add,Lin.mul,Lin.mul,paid_upto h.z0,clip_length (height_nn ..),s.root_eq h] at covered
  exact covered

end Sole
end
end DD.Early
