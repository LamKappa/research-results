import RP.SF167.SeatLoad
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

include a in
omit [Fintype E] [DecidableEq D] in
theorem same_load (ht : t ∈ T) (hu : U ∈ traffic g P F t J) :
    holder g t U=chamber g t J :=
  (post_owner a.clock ht (mem_filter.mp hu).1 (mem_filter.mp hu).2).2.symm

theorem standard_load (ht : t ∈ T) (hn : a.usualGroup t (chamber g t J))
    (hu : U ∈ traffic g P F t J)
    (hm : mixed g P F (word g U)) :
    2*Price.a/((owners g P F (word g U)).card:ℚ)+2*B.adjust J ≤
      B.requestAt J ⟨t,U⟩ * (count g P F t J:ℚ) := by
  have hv : standard a ⟨t,U⟩ := by
    change a.usualGroup t (holder g t U)
    rwa [same_load (a:=a) ht hu]
  have hy := (B.adjustment J).2.1
  have h₂ := occupied_two (card_pos.mpr ⟨U,hu⟩ : 0 < count g P F t J)
  let N : ℚ := (owners g P F (word g U)).card
  have hg := B.cost_nn J ⟨t,U⟩
  rcases h₂.eq_or_lt with h|h
  · have hx : low g P F (⟨t,U⟩ : Occ V E).1 J := h.symm
    simp only [requestAt,letter,hm,ite_true,obligation,principal,bonusFor,hv,hx,nc,←h,
      Nat.cast_ofNat]
    rw [mul_div_assoc]
    linarith only [hy]
  have hx : ¬low g P F (⟨t,U⟩ : Occ V E).1 J := Ne.symm h.ne
  have hh : (3:ℚ) ≤ count g P F t J := by exact_mod_cast Nat.succ_le_of_lt h
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hg)
  change 2*Price.a/N+2*B.adjust J ≤ _
  simp only [requestAt,letter,hm,ite_true,obligation,principal,bonusFor,hv,hx,ite_false,nc]
  have he : 2*Price.a/(3*N) * 3 = 2*Price.a/N := by ring
  unfold N at *
  linarith only [he,hy]

theorem multiple_group (ht : t ∈ T) (hu : U ∈ traffic g P F t J)
    (hn : a.usualGroup t C) (hJ : J ∈ presentOwners g P F t C)
    (hc : 2 ≤ (presentOwners g P F t C).card) :
    2*Price.a/((presentOwners g P F t C).card:ℚ)+2*B.adjust J ≤
      B.requestAt J ⟨t,U⟩ * (count g P F t J:ℚ) := by
  have h₀ := (present_at.mp hJ).2
  have h₁ := (same_load (a:=a) ht hu).trans h₀
  have he : 0 ≤ 2*Price.a := mul_nonneg (by norm_num) Price.g0.le
  by_cases hm : mixed g P F (word g U)
  · have hs := card_le_card (beneath a.clock ht (mem_filter.mp hu).1)
    rw [h₁] at hs
    apply le_trans _ (B.standard_load ht (h₀.symm ▸ hn) hu hm)
    exact add_le_add (div_le_div_of_nonneg_left he (Nat.cast_pos.mpr
       (lt_trans (by decide : 0<1) hm)) (Nat.cast_le.mpr hs)) le_rfl
  have ho := position_exclusive (mem_filter.mp hu).2 hm
  have hr : a.normal t U := show a.usualGroup t (holder g t U) from h₁.symm ▸ hn
  rw [B.charge_site (b:=⟨t,U⟩) (a.ordinary_group ht (mem_filter.mp hu).1 hr).1 ho]
  refine le_trans (add_le_add ?_ le_rfl) (B.min_count ht hu ho)
  have hx := div_le_div_of_nonneg_left he (show (0:ℚ)<2 by norm_num)
    (show (2:ℚ) ≤ (presentOwners g P F t C).card by exact_mod_cast hc)
  linarith only [hx]

theorem share (ht : t ∈ T) (hn : a.usualGroup t C) (hJ : J ∈ presentOwners g P F t C)
    (hc : 2 ≤ (presentOwners g P F t C).card) :
    2*Price.a/((presentOwners g P F t C).card:ℚ)+2*B.adjust J ≤ B.load J t := by
  let k := 2*Price.a/((presentOwners g P F t C).card:ℚ)+2*B.adjust J
  have hp : (0:ℚ)<count g P F t J := Nat.cast_pos.mpr (present_at.mp hJ).1
  have hh := sum_le_sum (s:=traffic g P F t J) fun _ hu =>
    (div_le_iff₀ hp).mpr (B.multiple_group ht hu hn hJ hc)
  rw [sum_const,nsmul_eq_mul] at hh
  exact (mul_div_cancel₀ k hp.ne').symm.trans_le hh

end Brief
end
end R67.Era.Season.Scene
