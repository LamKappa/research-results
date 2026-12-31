import DD.Early.Goods
import DD.Early.Loan
/-! Resolve one clear opening indicator per height. The coefficient
of the whole branch is booked before looking at any third or fourth
marked leaf. -/
namespace DD.Early
open KSum Finset Price Clock Twig Budget
noncomputable section
variable {V ι : Type} [DecidableEq V]

theorem none_carry {t : BTree V} {w : ℝ} {S : Finset V}
    (h : t.Nonneg) (hw : 0 ≤ w) (empty : Disjoint (labels t) S) :
    (quote S t w).carry = 0 := by
  induction t generalizing w with
  | tip => rfl
  | fork v i a j b l r =>
    obtain ⟨hi,ha,hj,hb⟩ := h
    rw [labels_fork,disjoint_union_left] at empty
    have z : j.rep ∉ S := disjoint_left.mp empty.2 (World.rep_in _)
    simp only [quote,remain,signal,ite_eq_left z,l hi ha empty.1,r hj hb empty.2,add_zero]
    exact max_eq_left (sub_nonpos.mpr ((min_le_right ..).trans hw))

namespace Site
variable (c : Site V)

def opens (l : ℝ) (S : Finset V) : ℝ := if c.limited S < l then 1 else 0
def ticket (A : World V ι) (l : ℝ) := premium A c.first c.second (c.opens l)
def common (A : World V ι) := 4/3*A.extra c.tree
def value (A : World V ι) (l : ℝ) := if l ≤ c.z then c.ticket A l else 0

theorem opens_anti (l : ℝ) : Antitone (c.opens l) := by
  intro S T st
  have a : c.limited S ≤ c.limited T := min_le_min le_rfl (c.rise st)
  unfold opens;split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith

theorem both_full : c.first ∈ labels c.tree ∧ c.second ∈ labels c.tree := by
  rw [tree,labels_fork]
  exact ⟨mem_union_left _ (World.rep_in _),mem_union_right _ (World.rep_in _)⟩

variable {c} {A : World V ι}
namespace OK
variable (h : c.OK A)
include h

theorem drop0 (S) : 0 ≤ c.openDrop S ∧ c.openDrop S ≤ c.z :=
  ⟨sub_nonneg.mpr (min_le_left ..),sub_le_self _ (le_min h.z0 (h.limited_range S).1)⟩

theorem event {l : ℝ} (pos : 0 < l) : Event (labels c.tree) (c.opens l) := by
  refine ⟨c.opens_anti _,?_,fun _ => by rw [opens];split <;> norm_num⟩
  intro S dis
  rw [tree,labels_fork,disjoint_union_left] at dis
  have e : c.limited S = 0 := by
    rw [limited,sumY,none_carry h.part.left.legal h.part.legal.2.1 dis.1,
      none_carry h.part.right.legal h.part.legal.2.2.2 dis.2,add_zero,min_eq_right h.k0]
  exact ite_eq_left (e.trans_lt pos)

theorem enough {l : ℝ} (pos : 0 < l) :
    c.common A ≤ c.ticket A l :=
  (h.event pos).basic h.part.sub (h.part.substantial trivial).le c.both_full.1 c.both_full.2

theorem linear :
    width (c.value A) = Budget.early (c.opening A) := by
  let g (l : ℝ) (S : Finset V) := slab (c.limited S) c.z l
  have eq : c.value A = fun l => premium A c.first c.second (g l) := by
    funext l
    by_cases e : l ≤ c.z
    · have k : g l = c.opens l := by funext S;simp [g,slab,opens,e]
      rw [value,ite_eq_left e,k];rfl
    · have k : g l = 0 := by funext S;simp [g,slab,e]
      rw [value,ite_eq_right e,k,map_zero]
  have pe : (fun S => width (fun l => g l S)) = c.openDrop := by
    funext S
    change width (slab _ _) = _
    rw [width_slab,max_eq_right h.z0,
      max_eq_right (le_min (h.limited_range S).1 h.z0),min_comm];rfl
  rw [eq,(prem_dep A _ _).swap width g,pe,premium_eq]
  rfl

theorem open_lower {g : ℝ → ℝ} (nonneg : ∀ l, 0 < l → 0 ≤ g l)
    (small : ∀ l, 0 < l → l ≤ c.z → g l ≤ c.ticket A l)
    (ends : ∀ l, c.z < l → g l = 0) : width g ≤ Budget.early (c.opening A) := by
  rw [←h.linear]
  refine width_le (c:=Price.cut) (u:=c.z) ?_ ?_ ?_
  · intro t ht
    rw [value];split
    · exact small _ ht ‹_›
    · exact (ends _ (lt_of_not_ge ‹_›)).le
  · intro t lt _
    rw [ends _ lt,value,ite_eq_right lt.not_ge]
  · intro t ht
    apply (sub_le_self _ (nonneg t ht)).trans
    rw [value];split
    · exact (h.event ht).upper .. 
    · exact cut_pos.le

theorem first_credit :
    c.common A*c.z ≤ Budget.early (c.opening A) := by
  have pos : 0 ≤ c.common A := mul_nonneg (by norm_num) (Δ_pos _)
  rw [← paid_upto h.z0,←Lin.mul]
  refine h.open_lower (fun t _ => mul_nonneg pos (upto_nonneg ..)) ?_ ?_
  · intro t ht le
    rw [upto,ite_eq_left le,mul_one];exact h.enough ht
  · exact fun t e => by rw [upto,ite_eq_right e.not_ge,mul_zero]

end OK
end Site
end
end DD.Early
