import RP.SF167.SeatPay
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

theorem simultaneous (ht : t ∈ T) (hp : privateTime g P F t J)
    (hJ : chosenLast g P F h T J) :
    2*Price.a+2*B.adjust J ≤ ∑ U ∈ traffic g P F t J,B.seat J ⟨t,U⟩ := by
  apply alone_paid (u₀:=(B.phase J).U) a.clock ht hp _ hJ.1
  obtain ⟨he,_,h₁,_,h₃⟩ := B.adjustment J
  refine ⟨by linarith only [he], (B.timing J).U, h₁, h₃, fun _ _ => B.seat_low hJ _,?_,?_,?_⟩
  · intro U hu
    have hx := B.singleton_low hJ ⟨t,U⟩ (mem_filter.mp hu).2
    have hn := (B.premium_range J ⟨t,U⟩).1
    unfold perSeat at hx
    linarith only [hx,hn]
  · intro U _ he
    simp [seat,hJ,letter,he]
  exact fun hc _ hu _ hw _ he => B.good_pair_pay hJ ht hp hc hu hw he

omit [Fintype E] [DecidableEq D] in
theorem repeat_size (a : Scene g P F h Y T) (ht : t ∈ T) (hu : U ∈ traffic g P F t J)
    (hJ : chosenLast g P F h T J)
    (hh : cheap g P F T t J (word g U)) : 4 ≤ count g P F t J := by
  obtain ⟨d,hd⟩ := last_named (qualified a.clock hJ).1
  have hw : waits g t d := by
    rw [wait_test a.clock ht,(last_iff.mp hd).2]
    exact owner_age a.clock ht (card_pos.mpr ⟨_,hu⟩)
  have hj := (mem_filter.mp hu).2
  have h₁ : positions g t d ⊆ traffic g P F t J :=
    (last_iff.mp hd).1 ▸ positions_of_demand (P:=P) (F:=F) hw
  have h₂ : showing g t (word g U) ⊆ traffic g P F t J := by
    intro W hw
    obtain ⟨ht,he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨ht,he.symm ▸ hj⟩
  have h₃ : Disjoint (positions g t d) (showing g t (word g U)) := by
    apply disjoint_left.mpr
    intro W hx he
    exact hd (hh.2 _ ((mem_filter.mp he).2 ▸ (at_site hw hx).2))
  have hq := card_le_card (union_subset h₁ h₂)
  rw [card_union_of_disjoint h₃,two_positions hw,show (showing g t (word g U)).card=2 from hh.1] at hq
  exact hq

theorem at_three (hJ : chosenLast g P F h T J)
    (he : ¬ cheap g P F T b.1 J (letter g b)) :
    (Price.a+2*B.adjust J)/3 ≤ B.seat J b := by
  have hh := B.singleton_low hJ b he
  have hu := (B.premium_range J b).1
  have hx := (B.adjustment J).2.2.2.1
  unfold perSeat at hh
  linarith only [hh,hu,hx]

theorem min_count (ht : t ∈ T) (hu : U ∈ traffic g P F t J)
    (hp : owners g P F (word g U)={J}) :
    Price.a+2*B.adjust J ≤ B.seat J ⟨t,U⟩ * (count g P F t J:ℚ) := by
  have hv := occupied_two (card_pos.mpr ⟨_,hu⟩ : 0<count g P F t J)
  have hn : 2 ≤ (count g P F t J:ℚ) := by exact_mod_cast hv
  by_cases hJ : chosenLast g P F h T J
  · rcases hv.eq_or_lt with he|he
    · have hh := terminal a.clock ht hu hp he.symm
      rw [seat,ite_eq_left hJ,ite_eq_left (show letter g (⟨t,U⟩ : Occ V E)=_ from hh),
        ←he,Nat.cast_ofNat]
      linarith only [Price.g0]
    have hx := (B.seat_range J ⟨t,U⟩).1
    by_cases hc : cheap g P F T t J (word g U)
    · have hm : 4 ≤ (count g P F t J:ℚ) := by exact_mod_cast repeat_size a ht hu hJ hc
      have hl := B.seat_low hJ ⟨t,U⟩
      unfold reduced at hl
      linarith only [hl,mul_le_mul_of_nonneg_left hm hx]
    have hm : 3 ≤ (count g P F t J:ℚ) := by exact_mod_cast (Nat.succ_le_of_lt he)
    linarith! only [B.at_three (b:=⟨t,U⟩) hJ hc,mul_le_mul_of_nonneg_left hm hx]
  rw [(B.adjust_off hJ).1,seat,ite_eq_right hJ]
  linarith only [mul_le_mul_of_nonneg_left hn Price.g0.le,Price.g0]

end Brief
end
end R67.Era.Season.Scene
