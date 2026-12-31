import DD.Early.Bands
import DD.Early.Adjacent
import DD.Budget.Box
namespace DD.Early
open Price KSum Clock Finset Twig Budget
noncomputable section
variable {V ι : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem height_le (t : BTree V) (w : ℝ) (ok : Sorted t) : heightAfter t w ≤ slack t w := by
  cases t with
  | tip => exact le_max_left ..
  | fork v i a j b =>
    let c := Site.mk v i a j b w
    change c.U ≤ remain (min c.left c.right) c.w
    unfold Site.U Site.z remain
    by_cases h : c.left ≤ c.right
    · rw [min_eq_left h]
      have k : c.k ≤ c.left := min_le_left ..
      rcases le_total c.w c.left with e|e
      · rw [min_eq_left e];exact max_le_max le_rfl (sub_le_sub_right k _)
      · rw [min_eq_right e,max_eq_left (sub_nonpos.mpr k)];exact le_max_left ..
    · exact False.elim (h ok.2.2.1)

namespace Site
variable (c : Site V)
def levelL := heightAfter c.i c.a + c.v'
def levelR := c.u + heightAfter c.j c.b
def level4 := heightAfter c.i c.a + heightAfter c.j c.b
def lenL := max 0 (min c.z c.u - c.levelL)
def lenR := max 0 (min c.z c.v' - c.levelR)
def len4 := max 0 (c.o - c.level4)

def noise (A : World V ι) (k : V) := three A.J A.G A.x c.first c.second k
def threeExtra (A : World V ι) (k : V) :=
  9/100*A.slice c.tree + 1/100*(1-A.slice c.tree)*c.noise A k
def fourExtra (A : World V ι) :=
    premium A c.first c.second (clear {trigger c.i,trigger c.j}) - c.common A

def claims (A : World V ι) (l : ℝ) :=
   c.common A * upto c.z l +
   c.threeExtra A (trigger c.i)*slab c.levelL (min c.z c.u) l +
   c.threeExtra A (trigger c.j)*slab c.levelR (min c.z c.v') l +
   c.fourExtra A * slab c.level4 c.o l

variable {c} {A : World V ι} {l : ℝ}

namespace OK
variable (h : c.OK A)
include h
omit h in
theorem base_nn (c : Site V) (A : World V ι) : 0 ≤ c.common A :=
  mul_nonneg (by norm_num) (Δ_pos _)

omit h in
theorem on_left (c : Site V) : trigger c.i ∈ labels c.tree := by
  rw [tree,labels_fork];exact mem_union_left _ (hits _)

omit h in
theorem on_right (c : Site V) : trigger c.j ∈ labels c.tree := by
  rw [tree,labels_fork];exact mem_union_right _ (hits _)

theorem three_nn {k : V} (mem : k ∈ labels c.tree) : 0 ≤ c.threeExtra A k := by
  have f := h.part.sub c.both_full.1
  have g := h.part.sub c.both_full.2
  have e := h.part.sub mem
  have m := A.rates.toCover
  have w : 0 ≤ c.noise A k := add_nonneg (add_nonneg (pair_bounds m f g).1
      (pair_bounds m f e).1) (pair_bounds m g e).1
  have b := θ_bounds (A.rate c.tree)
  exact add_nonneg (mul_nonneg (by norm_num) b.1)
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr b.2)) w)

theorem three_value {k : V} (mem : k ∈ labels c.tree) :
    c.common A + c.threeExtra A k ≤ premium A c.first c.second (clear {k}) := by
  have t := triple h.part.sub (h.part.substantial trivial).le c.both_full.1 c.both_full.2 mem
  unfold triplePay at t
  rw [add_assoc] at t
  exact t

theorem four_nn : 0 ≤ c.fourExtra A := by
  apply sub_nonneg.mpr
  have sub : ({trigger c.i,trigger c.j} : Finset V) ⊆ labels c.tree := by
    simp [insert_subset_iff,(on_left c),(on_right c)]
  exact (Event.clear sub).basic h.part.sub (h.part.substantial trivial).le c.both_full.1 c.both_full.2

theorem pay_point (hl : 0 < l) (hz : l ≤ c.z) : c.claims A l ≤ c.ticket A l := by
  have l1 : c.v' ≤ c.levelL := le_add_of_nonneg_left (height_nn ..)
  have l2 : c.u ≤ c.levelR := le_add_of_nonneg_right (height_nn ..)
  have a := h.overlap_range.2.1
  have b := h.overlap_range.2.2.1
  rw [claims,upto,ite_eq_left hz,mul_one,slab,slab,slab]
  split
  · rename_i left
    have m2 : ¬(c.levelR < l ∧ l ≤ min c.z c.v') := by
      intro e;linarith [(le_min_iff.mp e.2).2,left.1]
    have m4 : ¬(c.level4 < l ∧ l ≤ c.o) := by intro e;linarith [e.2,left.1]
    rw [ite_eq_right m2,ite_eq_right m4,mul_one,mul_zero,mul_zero,add_zero,add_zero,
      ticket,h.left_only left.1 left.2]
    exact h.three_value (on_left c)
  rw [mul_zero,add_zero]
  split
  · rename_i right
    have m4 : ¬(c.level4 < l ∧ l ≤ c.o) := by intro e;linarith [e.2,right.1]
    rw [ite_eq_right m4,mul_zero,add_zero,mul_one,ticket,h.right_only right.1 right.2]
    exact h.three_value (on_right c)
  rw [mul_zero,add_zero]
  split
  · rename_i both
    rw [ticket,h.open_pair both.1 both.2,mul_one,fourExtra]
    exact le_of_eq (by ring)
  rw [mul_zero,add_zero]
  exact h.enough hl

theorem pay_open :
    c.common A*c.z + c.threeExtra A (trigger c.i)*c.lenL +
    c.threeExtra A (trigger c.j)*c.lenR + c.fourExtra A*c.len4 ≤
    Budget.early (c.opening A) := by
  have l1 : 0 ≤ c.levelL := add_nonneg (height_nn ..) (le_max_left ..)
  have l2 : 0 ≤ c.levelR := add_nonneg (le_max_left ..) (height_nn ..)
  have l3 : 0 ≤ c.level4 := add_nonneg (height_nn ..) (height_nn ..)
  have t : width (c.claims A) ≤ Budget.early (c.opening A) := by
    refine h.open_lower ?_ (fun _ => h.pay_point) ?_
    · intro l _
      have nn (a b : ℝ) : 0 ≤ slab a b l := by unfold slab;split <;> norm_num
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (base_nn c A) (upto_nonneg ..))
        (mul_nonneg (h.three_nn (on_left c)) (nn ..)))
        (mul_nonneg (h.three_nn (on_right c)) (nn ..))) (mul_nonneg h.four_nn (nn ..))
    · intro l gt
      have ar := h.overlap_range.2.2.2.1.trans (show c.d ≤ c.z from min_le_right ..)
      have lt := gt.not_ge
      simp [claims,upto,slab,lt,(ar.trans_lt gt).not_ge]
  unfold claims at t
  simp only [Lin.add,Lin.mul,paid_upto h.z0,clip_length l1,clip_length l2,clip_length l3] at t
  exact t
end OK
end Site
end
end DD.Early
