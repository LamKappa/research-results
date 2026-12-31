import RP.SF167.NamedTrigger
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


def perSeat (J : Finset V) := (Price.a+B.adjust J)/2
def reduced (J : Finset V) := Price.a/4+B.adjust J/2
def premium (J : Finset V) (b : Occ V E) :=
  if letter g b ∈ a.designated B.v J then 0
  else if B.extraSeat J b then (B.phase J).U else -(B.phase J).U
def seat (J : Finset V) (b : Occ V E) :=
  if chosenLast g P F h T J then
    if letter g b=finalMask g P F T J then Price.a+B.adjust J
    else if cheap g P F T b.1 J (letter g b) then B.reduced J
    else B.perSeat J+B.premium J b
  else 2*Price.a/3

theorem positives (J : Finset V) :
    0 ≤ B.reduced J ∧ B.reduced J ≤ B.perSeat J-(B.phase J).U ∧
      (B.phase J).U ≤ B.perSeat J ∧ 0 ≤ B.perSeat J ∧
      B.adjust J ≤ Price.K ∧ (B.phase J).U ≤ Price.K := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := B.adjustment J
  have h₅ := h₁.trans (B.timing J).cap
  have h₆ := (B.timing J).U
  unfold perSeat reduced
  exact ⟨by linarith only [h₀],by linarith only [h₂,h₃,Price.g0],
    by linarith only [h₂,h₆],by linarith only [h₀,Price.g0],h₅,by
      norm_num [Price.a,activityRate,Price.K,Price.grid] at h₂ h₅ ⊢
      linarith only [h₂,h₅]⟩

theorem premium_range (J : Finset V) (b : Occ V E) :
    -(B.phase J).U ≤ B.premium J b ∧ B.premium J b ≤ (B.phase J).U := by
  unfold premium
  split_ifs <;> constructor <;> linarith only [(B.timing J).U]

theorem seat_range (J : Finset V) (b : Occ V E) : 0 ≤ B.seat J b ∧ B.seat J b ≤ 2 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := B.positives J
  obtain ⟨h₆,h₇⟩ := B.premium_range J b
  unfold reduced perSeat at *
  unfold seat reduced perSeat
  have hh := (B.adjustment J).1
  split_ifs <;> constructor <;>
    norm_num [Price.a,activityRate,Price.K,Price.grid] at * <;> linarith

theorem singleton_low (hJ : chosenLast g P F h T J) (J' : Occ V E)
    (hh : ¬ cheap g P F T J'.1 J (letter g J')) :
    B.perSeat J+B.premium J J' ≤ B.seat J J' := by
  rw [seat,ite_eq_left hJ]
  split
  next =>
    have h₀ := (B.premium_range J J').2.trans (B.positives J).2.2.1
    unfold perSeat at *
    linarith only [h₀]
  exact le_rfl

theorem seat_low (hJ : chosenLast g P F h T J) (b : Occ V E) :
    B.reduced J ≤ B.seat J b := by
  by_cases hm : cheap g P F T b.1 J (letter g b)
  · rw [seat,ite_eq_left hJ]
    split
    · have hv := (B.adjustment J).1
      unfold reduced
      linarith only [hv,Price.g0]
    exact le_rfl
  apply le_trans _ (B.singleton_low hJ b hm)
  linarith only [(B.positives J).2.1,(B.premium_range J b).1]

theorem good_pair_pay (hJ : chosenLast g P F h T J)
    (ht : t ∈ T) (hp : privateTime g P F t J) (hc : count g P F t J ≤ 4)
    (hu : U ∈ goodSites g P F T t J) (hw : W ∈ goodSites g P F T t J)
    (he : word g U+word g W=finalMask g P F T J) :
    Price.a+B.adjust J ≤ B.seat J ⟨t,U⟩+B.seat J ⟨t,W⟩ := by
  have hu' := B.singleton_low hJ ⟨t,U⟩ (mem_filter.mp hu).2
  have hw' := B.singleton_low hJ ⟨t,W⟩ (mem_filter.mp hw).2
  have hq : word g U ∈ a.designated B.v J ↔ word g W ∈ a.designated B.v J :=
    ⟨fun hx => selected_pair hx he,fun hx => selected_pair hx ((add_comm ..).trans he)⟩
  have h₃ : 0 ≤ B.premium J ⟨t,U⟩+B.premium J ⟨t,W⟩ := by
    by_cases h₀ : word g U ∈ a.designated B.v J
    · simp only [premium,letter,ite_eq_left h₀,ite_eq_left (hq.mp h₀),add_zero,le_refl]
    have h₁ := mt hq.mpr h₀
    have hv := (B.timing J).U
    have hm : ¬B.extraSeat J ⟨t,U⟩ → ¬ B.extraSeat J ⟨t,W⟩ → (B.phase J).U=0 := by
      intro hx hy
      exact le_antisymm (le_of_not_gt (fun h => h₀ (B.eligible_pair ht hp hu hw hc he hx hy h).1)) hv
    simp only [premium,letter,ite_eq_right h₀,ite_eq_right h₁]
    split_ifs <;> first | linarith only [hv] | (rename_i hh' hh''; rw [hm hh' hh''];simp)
  unfold perSeat at *
  linarith only [hu',hw',h₃]
end Brief
end
end R67.Era.Season.Scene
