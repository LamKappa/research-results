import RP.SF165.Ledger.Missing

namespace R65.Test
open R67 R67.Guard Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {v : E → Mask D}
    {u l : E × E} {e j : E} {a b d : D} {x y : Mask D} {J : Finset V}
    {R S : Finset D}
    (hm : g.Minimal P F) (hr : g.Routing P F v)

/-- A candidate pair agrees with the prescribed anchors and the full
sum. Neither target needs to appear as an actual edge. -/
structure Match (F : Finset E) (v : E → Mask D) (a b : D) (x y : Mask D)
    (u : E × E) : Prop where
  first : u.1 ∈ F
  second : u.2 ∈ F
  positive : v u.1 a ≠ 0
  negative : v u.2 a = 0
  endmark : v u.2 b ≠ 0
  full : v u.1 + v u.2 = x + y

abbrev Subcase := Bool × Bool
def Zone (g : Net V E D) (P F : Finset E) (a b : D) (k : Subcase) (u : E × E) :=
  tip g b k.1 ∈ branch g P F a u.2 ∧
    (tip g b k.1 ∈ branch g P F a u.1 ↔ k.2 = true)

def extra (v : E → Mask D) (x y : Mask D) (u : E × E) (d : D) :=
  x d = 0 ∧ y d = 0 ∧ v u.1 d ≠ 0

variable (he : g.target P F a = g.target P F b)
    (hu : Match F v a b x y u)
include hm hr he hu
theorem face (d : D) :
    v u.2 d ≠ 0 ↔ across (branch g P F a u.2) (g.ask d).1 (g.ask d).2 :=
  description hm hr hu.second (he.trans (g.owned hm hr hu.second hu.endmark)) d

theorem categorized : ∃ k, Zone g P F a b k u := by
  have h := (face hm hr he hu b).mp hu.endmark
  have h₀ : ∃ t, tip g b t ∈ branch g P F a u.2 := by
    by_cases hl : (g.ask b).1 ∈ branch g P F a u.2
    · exact ⟨true,hl⟩
    · exact ⟨false,Classical.byContradiction fun hy => h (iff_of_false hl hy)⟩
  obtain ⟨t,ht⟩ := h₀
  exact ⟨(t,decide (tip g b t ∈ branch g P F a u.1)),ht,decide_eq_true_iff.symm⟩

theorem avoids : (g.ask a).2 ∉ branch g P F a u.2 := by
  have hh := (face hm hr he hu a).not.mp (not_not.mpr hu.negative)
  exact fun hx => g.not_face _ _ _ ((not_not.mp hh).mpr hx)

theorem wings (hj : j ∈ line F v a) :
    branch g P F a u.2 ⊆ branch g P F a j ∨
      Disjoint (branch g P F a u.2) (branch g P F a j) := by
  obtain ⟨hj,hv⟩ := mem_filter.mp hj
  rcases g.face_nested (P ∪ F) (g.ask a).1 u.2 (mem_union_right _ hu.second)
      j (mem_union_right _ hj) with h₀|h₀|h₀
  · exact Or.inl h₀
  · exact (avoids hm hr he hu (h₀ (pole hm hr hj hv))).elim
  exact Or.inr h₀

theorem outside_cross (hd : extra v x y u d) :
    across (branch g P F a u.2) (g.ask d).1 (g.ask d).2 := by
  apply (face hm hr he hu d).mp
  intro h
  have hx := congrFun hu.full d
  simp only [Pi.add_apply,h,hd.1,hd.2.1,add_zero] at hx
  exact hd.2.2 hx

end
end R65.Test
