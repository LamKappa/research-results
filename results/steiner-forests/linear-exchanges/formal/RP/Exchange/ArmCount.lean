import RP.Exchange.Components
/-! A direct count of non-root pieces carrying a terminal on one arm. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n : ℕ}
variable (R : Finset (Old d b n)) (A : Finset (Leaf d b n)) (i : Arm d b)

def localLeaves := A.filter (fun x => x.1 = i)
def pieces := ((localLeaves A i).image (mark R)).erase none
def tags := (A.image (mark R)).erase none
def load := (pieces R univ i).card

def ordinary := univ.filter fun j : Fin n => sp i j.castSucc ∈ R
def removedTips := univ.filter fun x : Tip n => leafId (i,x) ∈ R
def removedSpecial := univ.filter fun u : Bool => leafId (i,.inr u) ∈ R
def lastCut : ℕ := if sp i (Fin.last n) ∈ R then 1 else 0
def missingStem := (ordinary R i).card + lastCut R i
def count := missingStem R i + (removedTips R i).card

theorem lastCut_le : lastCut R i ≤ 1 := by unfold lastCut;split <;> omega
theorem specials_le : (removedSpecial R i).card ≤ 2 :=
  (card_le_univ _).trans_eq (by simp)

theorem mark_in {x : Tip n} (hm : mark R (i,x) ≠ none) :
    mark R (i,x) ∈ pieces R univ i :=
  mem_erase.mpr ⟨hm,mem_image.mpr ⟨(i,x),by simp [localLeaves], rfl⟩⟩

theorem deleted_bound : (removedTips R i).card ≤ load R i := by
  apply card_le_card_of_injOn (fun x : Tip n => some (leafId (i,x)))
  · intro t ht
    have he : mark R (i,t) = some (leafId (i,t)) := ite_eq_left (mem_filter.mp ht).2
    change some (leafId (i,t)) ∈ pieces R univ i
    rw [← he]
    exact mark_in _ _ (by rw [he];simp)
  · intro x _ y _ he
    exact Sum.inr.inj (congrArg Prod.snd (Option.some.inj he))

theorem cut_stem {p : Stem n} (hp : sp i p ∈ R) (x : Tip n) (he : atPos x = p) :
    mark R (i,x) = some (leafId (i,x)) ∨ mark R (i,x) = some (sp i p) := by
  unfold mark
  split
  · exact .inl rfl
  right
  simp only [he,advance,ite_eq_left hp]

theorem cut_nonroot {p : Stem n} (hp : sp i p ∈ R) (x : Tip n) (he : atPos x = p) :
    mark R (i,x) ≠ none := by
  rcases cut_stem R i hp x he with h|h <;> rw [h] <;> simp

def earlyTags := (ordinary R i).image fun j => mark R (i,.inl j)
def endTags := (removedSpecial R i).image fun u => mark R (i,.inr u)

theorem early_card : (earlyTags R i).card = (ordinary R i).card := by
  apply card_image_iff.mpr
  intro p hp q hq he
  rcases cut_stem R i (p:=p.castSucc) (mem_filter.mp hp).2 (.inl p) rfl with h|h <;>
    rcases cut_stem R i (p:=q.castSucc) (mem_filter.mp hq).2 (.inl q) rfl with h'|h' <;>
    simp [h,h',leafId,sp] at he <;> exact he

theorem end_card : (endTags R i).card = (removedSpecial R i).card := by
  apply card_image_iff.mpr
  intro p hp q hq he
  simp [mark, (mem_filter.mp hp).2, (mem_filter.mp hq).2] at he
  exact Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd he))

theorem early_sub : earlyTags R i ⊆ pieces R univ i := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  exact mark_in _ _ (cut_nonroot R i (p:=p.castSucc) (mem_filter.mp hp).2 _ rfl)
theorem end_sub : endTags R i ⊆ pieces R univ i := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  exact mark_in _ _ (by simp [mark,(mem_filter.mp hu).2])

theorem early_special_bound :
    (ordinary R i).card + (removedSpecial R i).card ≤ load R i := by
  have hd : Disjoint (earlyTags R i) (endTags R i) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨u,hu,heq⟩ := mem_image.mp he'
    have hs : mark R (i,.inr u) = some (leafId (i,.inr u)) := ite_eq_left (mem_filter.mp hu).2
    rcases cut_stem R i (p:=p.castSucc) (mem_filter.mp hp).2 (.inl p) rfl with h|h <;>
      simp [hs,h,leafId,sp] at heq
  rw [← early_card, ← end_card, ← card_union_of_disjoint hd]
  exact card_le_card (union_subset (early_sub R i) (end_sub R i))

theorem stem_bound : missingStem R i ≤ load R i := by
  by_cases h : sp i (Fin.last n) ∈ R
  · have ht : mark R (i,.inr false) ∉ earlyTags R i := by
      intro he
      obtain ⟨p,hp,heq⟩ := mem_image.mp he
      rcases cut_stem R i (p:=p.castSucc) (mem_filter.mp hp).2 (.inl p) rfl with h₁|h₁ <;>
        rcases cut_stem R i h (.inr false) rfl with h₂|h₂ <;>
        simp [h₁,h₂,leafId,sp] at heq
    rw [missingStem,lastCut,ite_eq_left h,← early_card,← card_insert_of_notMem ht]
    exact card_le_card (insert_subset (mark_in _ _ (cut_nonroot R i h _ rfl)) (early_sub R i))
  rw [missingStem,lastCut,ite_eq_right h]
  have := early_special_bound R i
  omega

theorem has_cut (hm : 0 < missingStem R i) :
    ∃ p : Stem n, sp i p ∈ R := by
  by_cases h : sp i (Fin.last n) ∈ R
  · exact ⟨_,h⟩
  rw [missingStem,lastCut,ite_eq_right h,add_zero] at hm
  obtain ⟨p,hp⟩ := card_pos.mp hm
  exact ⟨_,(mem_filter.mp hp).2⟩

theorem attachment (hm : 0 < missingStem R i) (hs : (removedSpecial R i).card < 2) :
    (removedTips R i).card + 1 ≤ load R i := by
  have ex : ∃ u : Bool, leafId ((i,Sum.inr u) : Leaf d b n) ∉ R := by
    by_contra! ha
    have h : removedSpecial R i = univ := eq_univ_iff_forall.mpr
      (fun u => mem_filter.mpr ⟨mem_univ _,ha u⟩)
    simp [h] at hs
  obtain ⟨u,hu⟩ := ex
  obtain ⟨p,hp⟩ := has_cut R i hm
  have hm' : mark R (i,.inr u) = stemTag R i (n+1) := ite_eq_right hu
  have hh := stemTag_cut R i (n+1) p p.isLt hp
  obtain ⟨v,hv,_⟩ := (stemTag_local R i (n+1)).resolve_left hh
  let f : Tip n → Part d b n := fun x => some (leafId (i,x))
  have hi : Function.Injective f := fun _ _ he => Sum.inr.inj (congrArg Prod.snd (Option.some.inj he))
  have hn : mark R (i,.inr u) ∉ (removedTips R i).image f := by
    simp [hm',hv,f,sp,leafId]
  rw [← card_image_of_injective _ hi,← card_insert_of_notMem hn]
  apply card_le_card
  apply insert_subset (mark_in _ _ (by rw [hm'];exact hh))
  intro e he
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  have he : mark R (i,t) = some (leafId (i,t)) := ite_eq_left (mem_filter.mp ht).2
  change some (leafId (i,t)) ∈ _
  rw [← he]
  exact mark_in _ _ (by rw [he];simp)

end
end Exchange
