import RP.SF165LP.SparColumns
import RP.SF167.OldCuts
import RP.SF167.Laminar

/-! The sharper local count in the size paragraph: active blocks
form a laminar family. Multiple records of a block do not create
multiple signatures. No assumptions on success or the edge order. -/
namespace R65.Journal.Spar
noncomputable section
open R67 R67.Matrix Finset
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  (g : Net V E D)

theorem regions_linear (P : Finset E) (h : History E) :
    (Hierarchy.regions g h P).card ≤ 2*Fintype.card V := by
  let C := Hierarchy.regions g h P
  have h0 (W) (hw : W ∈ C) : W.Nonempty ∧ W ⊆ univ := by
    obtain ⟨B,_,hb⟩ := Hierarchy.appears hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    exact ⟨⟨v,g.block_self _ _⟩,subset_univ _⟩
  have hh : Split.Nested id C := by
    intro A ha B hb
    by_cases hd : Disjoint A B
    · exact .inr (.inr hd)
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hd
    rcases Hierarchy.nested g P h v A (mem_filter.mpr ⟨ha,hv⟩)
        B (mem_filter.mpr ⟨hb,hw⟩) with hab|hba
    · exact .inl hab
    · exact .inr (.inl hba)
  rcases C.eq_empty_or_nonempty with he|⟨W,hw⟩
  · change C.card ≤ _
    rw [he,card_empty]
    exact Nat.zero_le _
  have hne : (univ : Finset V).Nonempty := (h0 W hw).1.mono (subset_univ W)
  have hl := Split.laminar univ hne C h0 hh
  rw [card_univ] at hl
  exact le_trans (Nat.le_succ _) hl

variable [Fintype E] [Fintype D] (es : List E)

theorem observed_linear (P : Finset E) :
    (observed g es P).card ≤ 2*Fintype.card V := by
  have hs : observed g es P ⊆
      (Hierarchy.regions g (g.ordinary es P) P).image (Hierarchy.vector g) := by
    intro i hi
    exact mem_image.mpr (Hierarchy.realizes hi)
  exact (card_le_card hs).trans (card_image_le.trans (regions_linear g P _))

variable [QCode E] [QCode D] (a : Front E D) (av : Finset E → ℚ)

theorem local_linear (P : Finset E) :
    size (caps g es P ++ charges g a av es P) ≤
      3 * Fintype.card E + 10 * Fintype.card V + 6 := by
  have ho := observed_linear g es P
  have hc : size (caps g es P) ≤ (observed g es P).card * 4 :=
    size_each_le _ _ (fun _ _ => le_rfl)
  rw [size_append]
  simp only [charges,size_cons,size_nil,Form.plus,Form.constant,Form.var,Form.times,
    Form.shift,total,earnings,Form.sum,List.length_append,List.length_cons,List.length_nil,
    List.length_map,length_serial,card_univ]
  omega

theorem across_linear (P : Finset E) (t : Sale.Slot) :
    size (across g a es P t) ≤ 5 * Fintype.card E + 2 * Fintype.card V + 1 := by
  have ho : ((invoice g a es P t).claim ∩ observed g es P).card ≤ 2 * Fintype.card V :=
    (card_le_card inter_subset_right).trans (observed_linear g es P)
  have he := size_edgeGate (emb t : Key E D → Key E D)
  simp only [across,size_append,size_cons,size_nil,Form.plus,Form.rename,total,claimForm,
    Form.sum,List.length_append,List.length_map,length_serial,card_univ]
  omega

end
end R65.Journal.Spar
