import RP.SF167.TripleService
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


theorem wide_table (hb : b ∈ book g T) (hn : 3≤nc g P F b) (hw : 4≤weight g F b) :
    Price.large (B.s (letter g b)) (B.s (letter g b)) (Pricing.fraction g P h (letter g b))
      (B.base (letter g b)) (B.state (letter g b)) (B.v (letter g b))
      (weight g F b) (nc g P F b) (wideFee g P F b) := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hl := size_of_owners a hb
  have hh := (B.price_ok hi).more
  dsimp only [Price.point,Price.largeBox] at hh
  rcases hw.eq_or_lt with hw|hw
  · rw [wideFee,←hw]
    have he : nc g P F b=3 ∨ nc g P F b=4 := by omega
    rcases he with he|he
    · rw [he,Nat.cast_ofNat,Nat.cast_ofNat,ite_eq_right (by decide : (3:ℕ)≠4)]
      exact hh.1
    rw [he,Nat.cast_ofNat,ite_eq_left rfl]
    exact hh.2.1
  have hc : Price.K≤Price.C := by norm_num [Price.K,Price.C,Price.grid]
  have he : (5:ℚ)≤weight g F b := by exact_mod_cast (show 5≤weight g F b from hw)
  have hk := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr he)
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hl) Price.c0.le
  have hv : 0≤wideFee g P F b := by
    unfold wideFee
    split
    · exact div_nonneg r_pos.le (by norm_num)
    exact le_rfl
  have hv' := mul_nonneg hv (B.nonneg _ hi)
  obtain ⟨h₁,h₂⟩ := hh.2.2
  rw [v] at hv' ⊢
  constructor
  · linarith only [h₁,hk,ht,hv']
  linarith only [h₂,hk,ht]

theorem large_known (hb : b ∈ book g T) (hn : 3≤nc g P F b) (hw : 4≤weight g F b)
    (hk : a.known (letter g b)) :
    B.claim b≤B.service D₀ (letter g b) b := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hm : mixed g P F (letter g b) := (by decide : 1<3).trans_le hn
  have hp := (B.wide_table hb hn hw).1
  have hx := (add_le_add_right (le_max_right _ _) _).trans hp
  have hh := (add_le_add_right (le_max_left _ _) _).trans hp
  have hq := add_nonneg (add_nonneg (B.extras_ge b) (arrived_nn a b)) (B.ready_ge (letter g b))
  rw [service,B.wide_raw hn,B.loan_yes hm hk]
  by_cases hs : standard a b
  · rw [B.due_std hb hm hs]
    linarith only [wide_base a hb hn,(B.upper_caps hb).1,hx,hq,B.ordinary_funds D₀ hb hs]
  rw [B.due_odd hb hm hs]
  have hh' := ((B.upper_caps hb).2).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℚ) |>.mpr (site_counts a hb).1) Price.c0.le)
  linarith only [hh,hh',hq,B.carry_nn D₀ hi]

theorem large_unknown (hb : b ∈ book g T) (hn : 3≤nc g P F b) (hw : 4≤weight g F b)
    (hk : ¬a.known (letter g b)) :
    B.claim b≤B.service D₀ (letter g b) b := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hm : mixed g P F (letter g b) := (by decide : 1<3).trans_le hn
  have hp := (B.wide_table hb hn hw).2
  have hv : 0≤wideFee g P F b := by unfold wideFee; split; exact div_nonneg r_pos.le (by norm_num); exact le_rfl
  obtain ⟨hs,hl,_⟩ := indistinct a hb hk
  have ht : (m₀ g P F b:ℚ)+1 ≤ nc g P F b := by exact_mod_cast hl
  rw [B.due_odd hb hm hs,service,B.wide_raw hn,B.loan_no hm hk]
  linarith only [hp,B.carry_nn D₀ hi,B.extras_ge b,arrived_nn a b,B.ready_ge (letter g b),
    (B.upper_caps hb).2,mul_le_mul_of_nonneg_right ht Price.c0.le,mul_nonneg hv (B.nonneg _ hi)]

theorem service_all (hb : b ∈ book g T) (hm : mixed g P F (letter g b)) :
    B.claim b≤B.service D₀ (letter g b) b := by
  have hs : 2 ≤ nc g P F b := hm
  rcases hs.eq_or_lt with h₂|h₃
  · exact B.pair_service D₀ hb h₂.symm
  have hw := size_of_owners a hb
  rcases (show 3 ≤ weight g F b from h₃.trans_le hw).eq_or_lt with he|he
  · exact B.three_service D₀ hb (by omega) he.symm
  by_cases hk : a.known (letter g b)
  · exact B.large_known D₀ hb h₃ he hk
  exact B.large_unknown D₀ hb h₃ he hk

end Brief
end
end R67.Era.Season.Scene
