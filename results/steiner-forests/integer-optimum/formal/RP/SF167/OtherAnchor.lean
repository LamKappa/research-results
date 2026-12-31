import RP.SF167.PostTotals
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable (D₀ : Comparison a cfg) (key : Mask D → D)


def matchFee (b : Occ V E) :=
  Price.credit (B.kind (letter g b)).preferred (m₀ g P F b) (e₀ a b)
def commonFee (b : Occ V E) :=
  if standard a b then (Price.b-B.peak (letter g b))*B.s (letter g b) else 0

theorem needed (ho : owners g P F (letter g b)={J,K}) (hn : J≠K)
    (hp : B.matchFee b≠0) :
    request g P F h T b.1 J K (letter g b) ∨ request g P F h T b.1 K J (letter g b) := by
  have hc : (e₀ a b=1 ∨ m₀ g P F b=2) ∨
      (m₀ g P F b=1 ∧ Pricing.priority g P h (letter g b)=true) := by
    by_contra hh
    apply hp
    simp only [matchFee,Price.credit,B.pref,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,ite_eq_right hh]
  have hp {L} (hL : L ∈ sites g P F b) : L=J ∨ L=K := by
    simpa only [sites,ho,mem_insert,mem_singleton] using hL
  rcases hc with (he|hm)|⟨hm,hh⟩
  · obtain ⟨L,hL⟩ := card_pos.mp (show 0<(future g P F h T b).card from
      zero_lt_one.trans_eq he.symm)
    obtain ⟨hL,hr⟩ := mem_filter.mp hL
    rcases hp hL with rfl|rfl
    · exact Or.inr (Or.inr hr)
    exact Or.inl (Or.inr hr)
  · have ha : smallSites g P F b={J,K} := by
      refine eq_of_subset_of_card_le ((filter_subset .. : smallSites g P F b ⊆ sites g P F b).trans (le_of_eq ho)) ?_
      rw [show (smallSites g P F b).card=2 from hm];simp [hn]
    have hJ := (mem_filter.mp (show J ∈ smallSites g P F b by simp [ha])).2
    have hK := (mem_filter.mp (show K ∈ smallSites g P F b by simp [ha])).2
    exact Or.inl (Or.inl ⟨hJ,Or.inl hK⟩)
  obtain ⟨L,hL⟩ := card_pos.mp (show 0<(smallSites g P F b).card from
    zero_lt_one.trans_eq hm.symm)
  obtain ⟨hL,hl⟩ := mem_filter.mp hL
  rcases hp hL with rfl|rfl
  · exact Or.inl (Or.inl ⟨hl,Or.inr hh⟩)
  exact Or.inr (Or.inl ⟨hl,Or.inr hh⟩)

theorem primary_funds (hb : b ∈ book g T) :
    B.commonFee b ≤ (if letter g b ∈ withinOwners a a.baseGroups then
      (1-Price.b₃-B.peak (letter g b))*B.s (letter g b) else 0) := by
  have hi := listed a.clock hb
  have hs := (B.amount hi).1
  obtain ⟨ht,hu⟩ := at_book.mp hb
  unfold commonFee
  split
  next hn =>
    have h₀ : letter g b ∈ withinOwners a a.baseGroups :=
      mem_filter.mpr ⟨hi,a.ordinary_group ht hu hn⟩
    rw [ite_eq_left h₀]
    exact mul_le_mul_of_nonneg_right (sub_le_sub Price.secondMass le_rfl) hs
  split
  · apply mul_nonneg _ hs
    linarith only [Price.firstMass,B.peak_bound (letter g b)]
  exact le_rfl

theorem shift_nn (i) : 0 ≤ (1-Price.omega₀)*B.shift i := by
  apply mul_nonneg (sub_nonneg.mpr Price.lowω.le)
  unfold shift
  split
  · exact le_max_left ..
  exact le_rfl

theorem secondary_funds (hb : b ∈ book g T) (hn : nc g P F b=2)
    (hk : a.known (letter g b)) :
    B.matchFee b*B.s (letter g b) ≤
      (if letter g b ∈ withinOwners a D₀.other then Price.b₃*B.s (letter g b) else 0)+
        supplement D₀ (letter g b) := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hs := B.amount hi
  have hz : 0 ≤ (if letter g b ∈ withinOwners a D₀.other then
       Price.b₃*B.s (letter g b) else 0) := by split; exact mul_nonneg Price.b0.le hs.1; exact le_rfl
  by_cases hp : B.matchFee b=0
  · rw [hp,zero_mul]
    exact add_nonneg hz (by unfold supplement;split <;> norm_num)
  have he : B.matchFee b=Price.b₃ := by
    unfold matchFee Price.credit at hp ⊢
    split
    · rfl
    next hx => exact (hp (ite_eq_right hx)).elim
  rw [he]
  by_cases hl : letter g b ∈ D₀.lostRows
  · rw [supplement,ite_eq_left hl]
    have he := mul_le_of_le_one_left hs.1 (show Price.b₃ ≤ 1 by norm_num [Price.b₃,Price.grid])
    linarith only [he,hs.2,Price.rate_le,hz]
  obtain ⟨J,K,hn,ho⟩ := card_eq_two.mp (show (owners g P F (letter g b)).card=2 from hn)
  obtain ⟨ht,hu⟩ := at_book.mp hb
  have hx : letter g b ∈ withinOwners a D₀.other :=
    mem_filter.mpr ⟨hi,hk,D₀.covers ht hu ho hn hk hl (B.needed ho hn hp)⟩
  rw [ite_eq_left hx,supplement,ite_eq_right hl,add_zero]

theorem pair_funds (hb : b ∈ book g T) (hn : nc g P F b=2)
    (hk : a.known (letter g b)) :
    B.commonFee b+B.matchFee b*B.s (letter g b) ≤ B.carry D₀ (letter g b) := by
  rw [carry,anchorRevenue]
  linarith only [B.primary_funds hb,B.secondary_funds D₀ hb hn hk,B.shift_nn (letter g b)]

theorem ordinary_funds (hb : b ∈ book g T) (hn : standard a b) :
    (Price.b-Price.omega₀)*B.s (letter g b) ≤ B.carry D₀ (letter g b) := by
  have hs : 0 ≤ B.s (letter g b) := (B.amount (listed a.clock hb)).1
  have ht := B.primary_funds hb
  rw [commonFee,ite_eq_left hn] at ht
  rw [carry,anchorRevenue]
  apply le_add_of_le_of_nonneg _ (by unfold supplement;split <;> norm_num)
  apply le_add_of_le_of_nonneg _ (B.shift_nn _)
  apply le_add_of_le_of_nonneg _ (by split;exact mul_nonneg Price.b0.le hs;exact le_rfl)
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (B.peak_bound _) _) hs) ht

end Brief
end
end R67.Era.Season.Scene
