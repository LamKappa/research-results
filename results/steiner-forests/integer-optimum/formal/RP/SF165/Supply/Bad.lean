import RP.SF165.Supply.Kruskal
import RP.SF165.Supply.Stars

/-! The projected readout is protected by the absence of a nonzero
annihilated row. The selected physical edges need only preserve this
property; the original named demands themselves remain unchanged. -/
namespace R65.Supply.Activation
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Net (tag)
open scoped Classical

open R65.Supply.Pins (Task Material material graph ship add Identifies)
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
    [DecidableEq D] [Fintype D] [QCode V] [QCode D] [QCode E]
    {g : Net V E D} {P F A W Z L : Finset E} {B : Finset (Mask D)}
    {R H : Finset D} {X J U : Finset V} {T K C K₀ : Finset (Material E D)}
    {e f : Material E D} {d : D} {x y : V} {m l : V → Bit} {z z' i j : Mask D}

def coordinate (z : Mask D) : Material E D → Bit := Sum.elim (fun _ => 0) z

def obey (g : Net V E D) (P : Finset E) (H : Finset D) (T : Finset (Material E D))
    (z : Mask D) (l : V → Bit) :=
  ∀ e ∈ T,(graph g P H).jump l e=coordinate z e
def readings (g : Net V E D) (R : Finset D) (z : Mask D) (l : V → Bit) :=
  ∀ d ∈ R, z d=g.sig l d

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq D] in
theorem coordinate_add (z z' : Mask D) (e : Material E D) :
    coordinate (z+z') e=coordinate z e+coordinate z' e := by
  cases e <;> simp [coordinate]

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq D] in
theorem coordinate_scale (z : Mask D) (e : Material E D) (a : Bit) :
    coordinate (a • z) e=a*coordinate z e := by
  cases e <;> simp [coordinate]

def bad (g : Net V E D) (P : Finset E) (H R : Finset D) (B : Finset (Mask D))
    (T : Finset (Material E D)) : Submodule Bit (Mask D) where
  carrier := {z | z ∈ rows id B ∧ ∃ l,readings g R z l ∧ obey g P H T z l}
  zero_mem' := by
    refine ⟨(rows id B).zero_mem,0,fun _ _ => ?_,?_⟩
    · simp [R67.Net.sig]
    intro e _
    cases e <;> simp [R67.Net.jump,coordinate]
  add_mem' := by
    rintro z z' ⟨hz,x,hx,h⟩ ⟨hz',y,hy,h'⟩
    refine ⟨(rows id B).add_mem hz hz',x+y,?_,?_⟩
    · intro d hd
      rw [Pi.add_apply,hx _ hd,hy _ hd]
      simp only [R67.Net.sig,Pi.add_apply];abel
    intro e he
    rw [jump_add,h _ he,h' _ he,coordinate_add]
  smul_mem' := by
    rintro a z ⟨hz,l,hl,h⟩
    refine ⟨(rows id B).smul_mem a hz,a • l,?_,?_⟩
    · intro d hd
      simp only [Pi.smul_apply,smul_eq_mul,hl _ hd,R67.Net.sig,mul_sub]
    intro e he
    rw [coordinate_scale,←h _ he]
    simp only [R67.Net.jump,Pi.smul_apply,smul_eq_mul,mul_sub]

def checks (g : Net V E D) (P : Finset E) (H R : Finset D)
    (B : Finset (Mask D)) (T : Finset (Material E D)) :=
  ∀ z ∈ bad g P H R B T,z=0

theorem obey.sub (h : obey g P H T z l) (hs : K ⊆ T) : obey g P H K z l :=
  fun _ he => h _ (hs he)

theorem bad_antitone (hs : K ⊆ T) :
    bad g P H R B T ≤ bad g P H R B K := by
  rintro _ ⟨hz,l,hl,h⟩
  exact ⟨hz,l,hl,h.sub hs⟩

theorem eq4 {a b c d : Bit} (h : a-b=c-d) : a-c=b-d := by
  apply sub_eq_zero.mp
  calc
    _ = a-b-(c-d) := by abel
    _ = 0 := sub_eq_zero.mpr h

theorem same_jump (h₁ : obey g P H T z l) (h₂ : obey g P H T z m)
    (hw : (graph g P H).walk T ((graph g P H).ends e).1 ((graph g P H).ends e).2) :
    (graph g P H).jump l e=(graph g P H).jump m e := by
  let G := graph g P H
  have h : G.closed T (l-m) := by
    intro a ha
    have ht : G.jump l a=G.jump m a := (h₁ a ha).trans (h₂ a ha).symm
    simp only [Pi.sub_apply]
    unfold R67.Net.jump at ht
    exact eq4 ht
  exact eq4 (G.walk_const hw h)

theorem checks.whole (hu : Identifies g P L R B) (hw : L ⊆ W) (H : Finset D) :
    checks g P H R B (material P W H) := by
  rintro z ⟨hz,l,hr,ht⟩
  apply hu z hz l _ hr
  intro e he
  exact sub_eq_zero.mp (ht (Sum.inl e)
    (inl_mem_disjSum.mpr (union_subset_union (Subset.refl P) hw he)))

theorem checks.real (hs : T ⊆ material P W H) (hc : checks g P H R B T) :
    Lift.detects g P (ship P T) (rows id B) := by
  intro l hp hq hz
  apply hc _ ⟨hz,l,fun _ _ => rfl,?_⟩
  intro e he
  rcases e with e|d
  · by_cases h : e ∈ P
    · exact sub_eq_zero.mpr (hp _ h)
    exact sub_eq_zero.mpr (hq e (mem_sdiff.mpr ⟨mem_toLeft.mpr he,h⟩))
  have hd := inr_mem_disjSum.mp (hs he)
  simp only [R67.Net.jump,R67.Net.sig,graph,Sum.elim_inr,ite_eq_left hd,coordinate]

omit [QCode E] [QCode D] [DecidableEq D] [Fintype D] in
theorem extraction (hs : K ⊆ material P W H) : ship P K ⊆ W := by
  intro e he
  obtain ⟨ht,hn⟩ := mem_sdiff.mp he
  exact (mem_union.mp (inl_mem_disjSum.mp (hs (mem_toLeft.mp ht)))).resolve_left hn

end
end R65.Supply.Activation
