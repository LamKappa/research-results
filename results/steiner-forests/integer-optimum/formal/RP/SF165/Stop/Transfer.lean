import RP.SF165.Stop.Board
import RP.SF165.Stop.Program

/-! The concrete comparison may be studied on a spanning subforest
of the paid prefix plus the same minimal completion. Neither the price
of a virtual ID nor any old ordinary grouping changes. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

namespace Transfer

theorem acyclic (h : F.card + (g.parts F).card = Fintype.card V) : g.forest F := by
  obtain ⟨T,ht,hf,hw⟩ := g.forestify F
  have he : g.parts T = g.parts F := by
    have hb : g.block T = g.block F := by
      funext x
      ext y
      rw [in_block,in_block]
      exact ⟨fun h => g.lift_walk h ht,hw _ _⟩
    rw [parts,parts,hb]
  have hs := g.forest_formula hf
  rw [he] at hs
  have eq := eq_of_subset_of_card_le ht (by omega)
  exact eq ▸ hf

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem count (V : Type) (F : Finset E) : (realIds V F).card = F.card := card_map _

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem real_subset (V : Type) (hs : H ⊆ F) : realIds V H ⊆ realIds V F :=
  map_subset_map.mpr hs

omit [Fintype V] in
theorem reach (g : Net V E D) (F : Finset E) (K : Finset (TrialID V E)) :
    g.overlay.overlay.walk (realIds V (realIds V F) ∪ realIds V K) x y ↔
      g.overlay.walk (realIds V F ∪ K) x y := by
  rw [realIds,realIds,realIds,← map_union]
  exact g.overlay.real_walk

theorem union_forest (hf : g.forest F) (hd : Disjoint F K)
    (hh : K.card + (g.parts (F ∪ K)).card = (g.parts F).card) :
    g.forest (F ∪ K) := by
  apply acyclic
  rw [card_union_of_disjoint hd,Nat.add_assoc,hh]
  exact g.forest_formula hf

theorem real_parts (g : Net V E D) (F : Finset E) :
    g.overlay.parts (realIds V F) = g.parts F := by
  have h : g.overlay.block (realIds V F) = g.block F := by
    funext x
    ext y
    rw [in_block,in_block,real_walk]
  rw [parts,parts,h]

theorem real_forest (hf : g.forest F) : g.overlay.forest (realIds V F) :=
  acyclic (by rw [count,real_parts];exact g.forest_formula hf)

variable {P : Finset E} {h : History E} {Z : Finset (TrialID V E)}

theorem replace (hw : g.Wood P F H) (Z : Finset (TrialID V E)) :
    g.overlay.parts (realIds V H ∪ Z) = g.overlay.parts (realIds V (P ∪ F) ∪ Z) := by
  have he : g.overlay.block (realIds V H ∪ Z) = g.overlay.block (realIds V (P ∪ F) ∪ Z) := by
    funext x
    ext y
    rw [in_block,in_block]
    refine ⟨fun ht => g.overlay.lift_walk ht (union_subset_union (real_subset V hw.sub)
      (Subset.refl Z)),?_⟩
    intro h'
    apply g.overlay.walk_iff_cut.mpr
    intro l hl
    obtain ⟨h₁,h₂⟩ := g.overlay.closed_union.mp hl
    apply g.overlay.walk_const h'
    refine g.overlay.closed_union.mpr ⟨?_,h₂⟩
    intro i hi
    exact g.overlay.walk_const (g.real_walk.mpr (hw.all _ _ (g.real_walk.mp
      (g.overlay.walk_edge hi)))) h₁
  rw [parts,parts,he]

theorem same_parts (hw : g.Wood P F H) :
    g.overlay.parts (realIds V H) = g.parts (P ∪ F) := by
  simpa only [union_empty] using (replace hw ∅).trans
    (show g.overlay.parts (realIds V (P ∪ F) ∪ ∅) = g.parts (P ∪ F) by rw [union_empty,real_parts])

theorem forest (hw : g.Wood P F H)
    (hi : Interface g P F h S p rank o Z a) :
    g.overlay.forest (realIds V H ∪ Z) := by
  have hd : Disjoint (realIds V H) Z := by
    apply disjoint_left.mpr
    intro u hu hz
    have hr := (g.group_dates hi.history _ hz).1
    cases u with
    | inl => contradiction
    | inr => exact fake_not_real hu
  apply union_forest (real_forest hw.acyclic) hd
  rw [replace hw, same_parts hw,← real_parts g (P ∪ F)]
  exact g.group_rank hi.history (subset_univ _)

end Transfer

end
end R65.Stop
