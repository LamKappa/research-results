import RP.SF167.FewPairs
import RP.SF167.OddComponents
namespace R67.Lift
noncomputable section
open Finset Module Submodule
open scoped Classical

variable {V E D I : Type} [DecidableEq E] [Fintype I] [DecidableEq D]
    [QCode D] [QCode E] [QCode I] [QCode V]
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    (g : Net V E D) (P : Finset E) (σ : I → Mask D)

abbrev Guess (V E I : Type) := Finset (Chord E I) × Finset (Vertex V I × Vertex V I)

def allGuesses (V E I : Type) [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    [Fintype I] :=
  (Parcel.picks (univ : Finset (Chord E I)) (Fintype.card I)) ×ˢ
    (Parcel.picks (univ : Finset (Vertex V I × Vertex V I)) (4*Fintype.card I))

def pieces (j : Guess V E I) := Few.buy (lift g P σ) j.2
def project (j : Guess V E I) := supply P j.1 (pieces g P σ j)
def check (j : Guess V E I) :=
  generates σ (j.1.image test) ∧ (lift g P σ).onNames j.1 (pieces g P σ j)
def offers := (allGuesses V E I).filter (check g P σ)
def menu := (offers g P σ).image (project g P σ)

theorem size : (menu g P σ).card ≤
    (Fintype.card E * (2^Fintype.card I * 2^Fintype.card I)+1)^Fintype.card I *
    ((Fintype.card V*2^Fintype.card I)*(Fintype.card V*2^Fintype.card I)+1)^(4*Fintype.card I) := by
  apply card_image_le.trans
  apply (card_le_card (filter_subset _ _)).trans
  rw [allGuesses,card_product]
  have he : Fintype.card (Mask I) = 2^Fintype.card I := by simp [Mask,Bit]
  have h₁ := Parcel.picks_bound (univ : Finset (Chord E I)) (Fintype.card I)
  have h₂ := Parcel.picks_bound (univ : Finset (Vertex V I × Vertex V I)) (4*Fintype.card I)
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,he] at h₁
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,he] at h₂
  exact Nat.mul_le_mul h₁ h₂

variable {g P σ}
theorem sound {Q : Finset E} (hq : Q ∈ menu g P σ) :
    Disjoint P Q ∧ detects g P Q (rows σ univ) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  have ht := (mem_filter.mp hj).2
  exact ⟨unpaid _ _ _,restored ht.1 ht.2⟩

theorem complete (hs : ∀ i, ∃ f, g.closed P f ∧ g.sig f=σ i) {Q : Finset E}
    (hQ : detects g P Q (rows σ univ)) :
    ∃ R ∈ menu g P σ,g.bill R ≤ g.bill Q := by
  obtain ⟨T,ht,J,hj,hc⟩ := quote hs hQ
  obtain ⟨W,hw,h₁,h₂⟩ := Few.exact (lift g P σ) _ _ hj ht.1
  have he : (T,W) ∈ offers g P σ := mem_filter.mpr
    ⟨mem_product.mpr ⟨Parcel.in_picks.mpr ⟨subset_univ _,ht.1⟩,hw⟩,ht.2,h₁⟩
  exact ⟨_,mem_image_of_mem _ he,(supply_cost (σ:=σ) _ _).trans
    ((add_le_add_left h₂ _).trans hc)⟩

omit [QCode D] [QCode E] [QCode V] [DecidableEq V] [Fintype E] in
theorem detection_iff {Q : Finset E} {S : Finset (Mask D)} :
    detects g P Q (rows id S) ↔
      ∃ b : Bid E D,b.buy=Q ∧ b.claim=S ∧ b.masks.card ≤ dim (rows id S) ∧ Bid.certified g P b := by
  refine ⟨certificate,?_⟩
  rintro ⟨b,rfl,rfl,_,hc⟩
  exact certified_detects _ _ hc

theorem offers_exact (hs : ∀ i, ∃ f, g.closed P f ∧ g.sig f=σ i)
    {S : Finset (Mask D)} (span : rows id S = rows σ univ) :
    (∀ Q ∈ menu g P σ, Disjoint P Q ∧ ∃ b : Bid E D, b.buy=Q ∧ b.claim=S ∧
      b.masks.card ≤ Fintype.card I ∧ Bid.certified g P b) ∧
    (∀ b : Bid E D, b.claim=S → Bid.certified g P b →
      ∃ Q ∈ menu g P σ,g.bill Q ≤ g.bill b.buy) := by
  constructor
  · intro Q hq
    obtain ⟨h₁,h₂⟩ := sound hq
    rw [←span] at h₂
    obtain ⟨b,hb,hc,hk,hf⟩ := certificate h₂
    rw [span] at hk
    exact ⟨h₁,b,hb,hc,hk.trans ((dim_rows_le _ _).trans_eq card_univ),hf⟩
  intro b hb hf
  apply complete hs
  rw [←span,←hb]
  exact certified_detects g P hf

end
end R67.Lift
