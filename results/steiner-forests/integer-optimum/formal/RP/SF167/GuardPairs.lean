import RP.SF167.GuardShores
namespace R67.Guard
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
  {g : Net V E D} {P F : Finset E} {v : E → Mask D}
  {e j r : E} {a b d : D} {x : V}

def paired (F : Finset E) (v : E → Mask D) (r : E) (a b : D) (i : E × E) :=
    i.1 ∈ F ∧ i.2 ∈ F ∧ v i.1+v i.2=v r ∧ v i.1 a ≠ 0 ∧ v i.2 b ≠ 0

variable (hm : g.Minimal P F) (hr : g.Routing P F v) (ht : r ∈ F) (ha : v r a ≠ 0)
    {u : E × E} (hu : paired F v r a b u)
include hm hr ht ha hu

omit [DecidableEq V] in
theorem partner_owner : g.target P F a = g.owner P F u.2 := by
  have hc := g.owned hm hr hu.2.1 hu.2.2.2.2
  by_cases he : v r b = 0
  · have hx : v u.1 b ≠ 0 := by
      have hh := congrFun hu.2.2.1 b
      intro h
      rw [Pi.add_apply,h,zero_add,he] at hh
      exact hu.2.2.2.2 hh
    exact (g.owned hm hr hu.1 hu.2.2.2.1).trans
      ((g.owned hm hr hu.1 hx).symm.trans hc)
  exact (g.owned hm hr ht ha).trans ((g.owned hm hr ht he).symm.trans hc)

theorem other_side :
    (g.ask a).2 ∉ branch g P F a u.2 := by
  have hm' : v u.2 a = 0 := by
    have he := congrFun hu.2.2.1 a
    rw [Pi.add_apply,(bit_cases _).resolve_left ha,
        (bit_cases _).resolve_left hu.2.2.2.1] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  have h := (description hm hr hu.2.1 (partner_owner hm hr ht ha hu) a).not.mp
    (not_not.mpr hm')
  exact fun hh => g.not_face _ _ _ ((not_not.mp h).mpr hh)

theorem side_in (hj : j ∈ F) (hj' : v j a ≠ 0)
    (hx : x ∈ branch g P F a u.2) (h : x ∈ branch g P F a j) :
    branch g P F a u.2 ⊆ branch g P F a j := by
  rcases g.face_nested (P ∪ F) (g.ask a).1 u.2 (mem_union_right _ hu.2.1)
      j (mem_union_right _ hj) with h₁|h₁|h₁
  · exact h₁
  · exact (other_side hm hr ht ha hu (h₁ (pole hm hr hj hj'))).elim
  exact (disjoint_left.mp h₁ hx h).elim

theorem side_out (hj : j ∈ F) (hj' : v j a ≠ 0)
    (hx : x ∈ branch g P F a u.2) (h : x ∉ branch g P F a j) :
    Disjoint (branch g P F a u.2) (branch g P F a j) := by
  rcases g.face_nested (P ∪ F) (g.ask a).1 u.2 (mem_union_right _ hu.2.1)
      j (mem_union_right _ hj) with h₁|h₁|h₁
  · exact (h (h₁ hx)).elim
  · exact (other_side hm hr ht ha hu (h₁ (pole hm hr hj hj'))).elim
  exact h₁

theorem both_cross (hd : v r d = 0) (hu' : v u.1 d ≠ 0) :
    across (branch g P F a u.2) (g.ask d).1 (g.ask d).2 := by
  apply (description hm hr hu.2.1 (partner_owner hm hr ht ha hu) _).mp
  intro hz
  have he := congrFun hu.2.2.1 d
  rw [Pi.add_apply,hz,add_zero,hd] at he
  exact hu' he

def tip (g : Net V E D) (b : D) (p : Bool) :=
  if p then (g.ask b).1 else (g.ask b).2
abbrev Code := Bool × Bool × Bool
def code (g : Net V E D) (P F : Finset E) (r : E) (a b : D) (k : Code) (u : E × E) : Prop :=
  (if k.1 then branch g P F a u.1 ⊆ branch g P F a r else
      branch g P F a r ⊆ branch g P F a u.1) ∧
    tip g b k.2.1 ∈ branch g P F a u.2 ∧
    (tip g b k.2.1 ∈ branch g P F a u.1 ↔ k.2.2 = true)

theorem coded : ∃ k, code g P F r a b k u := by
  have h₁ : ∃ l : Bool, if l then branch g P F a u.1 ⊆ branch g P F a r else
      branch g P F a r ⊆ branch g P F a u.1 := by
    rcases comparable hm hr hu.1 hu.2.2.2.1 ht ha with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  have h₂ : ∃ p : Bool, tip g b p ∈ branch g P F a u.2 := by
    have h := (description hm hr hu.2.1 (partner_owner hm hr ht ha hu) b).mp hu.2.2.2.2
    by_cases hx : (g.ask b).1 ∈ branch g P F a u.2
    · exact ⟨true,hx⟩
    exact ⟨false, Classical.byContradiction fun hy => h (iff_of_false hx hy)⟩
  obtain ⟨l,hl⟩ := h₁
  obtain ⟨p,hp⟩ := h₂
  exact ⟨(l,p,decide (tip g b p ∈ branch g P F a u.1)),hl,hp,decide_eq_true_iff.symm⟩

end
end R67.Guard
