import RP.SF167.Separators
namespace R67.Guard
open Finset
open scoped Classical
noncomputable section

variable {V E D : Type}
def across (S : Finset V) (x y : V) := ¬(x ∈ S ↔ y ∈ S)

theorem middle {A B C : Finset V} {x y : V} (ha : A ⊆ B) (hb : B ⊆ C)
    (hx : across A x y) (hy : across C x y) : across B x y := by
  unfold across at *
  have h₁ : x ∈ A → x ∈ B := fun h => ha h
  have h₂ : y ∈ A → y ∈ B := fun h => ha h
  have h₃ : x ∈ B → x ∈ C := fun h => hb h
  have h₄ : y ∈ B → y ∈ C := fun h => hb h
  tauto
theorem outside {A B C : Finset V} {x y : V} (ha : A ⊆ B) (hb : Disjoint C B)
    (hx : across A x y) (hy : across C x y) : across B x y := by
  have hu : x ∈ C → x ∉ B := fun h => disjoint_left.mp hb h
  have hv : y ∈ C → y ∉ B := fun h => disjoint_left.mp hb h
  have h₁ : x ∈ A → x ∈ B := fun h => ha h
  have h₂ : y ∈ A → y ∈ B := fun h => ha h
  unfold across at *
  tauto

theorem inside {A B C : Finset V} {x y : V} (ha : A ⊆ B) (hb : C ⊆ A)
    (hx : across B x y) (hy : across C x y) : across A x y :=
  middle hb ha hy hx

variable [DecidableEq E] [Fintype V] [DecidableEq V]
variable {g : Net V E D} {P F : Finset E} {v : E → Mask D}
   {e j : E} {a d : D} {x : V}

def branch (g : Net V E D) (P F : Finset E) (a : D) (e : E) :=
    g.face (P ∪ F) (g.ask a).1 e

theorem shore (hm : g.Minimal P F) (hr : g.Routing P F v)
    (he : e ∈ F) (hx : g.walk (P ∪ F) (g.ends e).1 x) :
    g.sig (Net.tag (g.face (P ∪ F) x e)) = v e := by
  let L := Net.tag (g.face (P ∪ F) x e)
  have hu : g.closed ((P ∪ F).erase e) L := g.face_closed _ _ _
  obtain ⟨c,hc,hf,hj,_⟩ := g.min_cut hm he
  have hne : e ∉ P := fun hi =>
    one_ne_zero (hj.symm.trans (sub_eq_zero.mpr (hc _ hi)))
  have hz : g.closed P L := fun i hi => hu _ (mem_erase.mpr
    ⟨fun h => hne (h ▸ hi),mem_union_left _ hi⟩)
  apply g.unique_row hr he hz _ (fun i hi h =>
    sub_eq_zero.mpr (hu _ (mem_erase.mpr ⟨h,mem_union_right _ hi⟩)))
  intro ht
  have hc' : g.closed (P ∪ F) L := by
    intro i hi
    by_cases h : i = e
    · rw [h];exact sub_eq_zero.mp ht
    exact hu _ (mem_erase.mpr ⟨h,hi⟩)
  have hw (y : V) (hy : g.walk (P ∪ F) y x) : g.walk ((P ∪ F).erase e) y x := by
    by_contra hny
    exact g.not_face _ _ e ((Net.tagged.mp (g.walk_const hy hc')).mp (g.in_face.mpr ⟨hy,hny⟩))
  have hy := (g.block_restrict (g.walk_edge (mem_union_right P he)) x).mp hx
  have cl : g.closed ((P ∪ F).erase e) c := by
    intro i hi
    obtain ⟨hi',hi⟩ := mem_erase.mp hi
    rcases mem_union.mp hi with h|h
    · exact hc _ h
    exact hf _ (mem_erase.mpr ⟨hi',h⟩)
  have hn := (g.walk_const (hw _ hx) cl).trans (g.walk_const (hw _ hy) cl).symm
  exact one_ne_zero (hj.symm.trans (sub_eq_zero.mpr hn))

theorem description (hm : g.Minimal P F) (hr : g.Routing P F v)
    (he : e ∈ F) (hx : g.target P F a = g.owner P F e) (d : D) :
    v e d ≠ 0 ↔ across (branch g P F a e) (g.ask d).1 (g.ask d).2 := by
  have hw := g.block_eq.mp hx.symm
  rw [← shore hm hr he hw]
  unfold Net.sig across branch
  exact not_congr (sub_eq_zero.trans Net.tagged)

theorem pole (hm : g.Minimal P F) (hr : g.Routing P F v) (he : e ∈ F)
    (ha : v e a ≠ 0) : (g.ask a).2 ∈ branch g P F a e := by
  have h := (description hm hr he (g.owned hm hr he ha) a).mp ha
  by_contra h'
  exact h (iff_of_false (g.not_face _ _ _) h')

theorem comparable (hm : g.Minimal P F) (hr : g.Routing P F v) (he : e ∈ F)
    (ha : v e a ≠ 0) (hj : j ∈ F) (hja : v j a ≠ 0) :
    branch g P F a e ⊆ branch g P F a j ∨ branch g P F a j ⊆ branch g P F a e := by
  rcases g.face_nested (P ∪ F) (g.ask a).1 e (mem_union_right _ he)
      j (mem_union_right _ hj) with h|h|h
  · exact .inl h
  · exact .inr h
  exact (disjoint_left.mp h (pole hm hr he ha) (pole hm hr hj hja)).elim

theorem nested_of_size (hm : g.Minimal P F) (hr : g.Routing P F v)
    (he : e ∈ F) (ha : v e a ≠ 0) (hj : j ∈ F) (hja : v j a ≠ 0)
    (hc : (branch g P F a e).card ≤ (branch g P F a j).card) :
    branch g P F a e ⊆ branch g P F a j := by
  rcases comparable hm hr he ha hj hja with hh|hh
  · exact hh
  exact (eq_of_subset_of_card_le hh hc).ge

end
end R67.Guard
