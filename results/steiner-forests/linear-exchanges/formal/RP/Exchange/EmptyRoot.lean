import RP.Exchange.Penalties

namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n : ℕ} (m : ℕ) (R : Finset (Old d b n))
  (A : Finset (Leaf d b n)) (i : Arm d b)

theorem no_stem_tag (hh : missingStem R i = 0) (j : ℕ) : stemTag R i j = none := by
  rcases stemTag_local R i j with h|⟨p,_,hp⟩
  · exact h
  cases p using Fin.lastCases with
  | last => simp [missingStem,lastCut,hp] at hh
  | cast p =>
    have h := card_pos.mpr (show (ordinary R i).Nonempty from
      ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩)
    unfold missingStem at hh
    omega

theorem special_one (hs : 0 < spike R i) (hp : i ∈ paidArms R A) :
    0 < (localLeaves (Diagram.specials A) i).card := by
  unfold spike at hs
  split at hs
  next h =>
    obtain ⟨hc,hq⟩ := h
    obtain ⟨u,hu⟩ := card_pos.mp (hq.symm ▸ Nat.zero_lt_one)
    let x : Tip n := .inr u
    have hx : x ∈ removedTips R i := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
    have hpos := card_pos.mpr (show (removedTips R i).Nonempty from ⟨_,hx⟩)
    unfold count at hc
    have hh : missingStem R i = 0 := by omega
    obtain ⟨t,ht⟩ := card_pos.mp (mem_filter.mp hp).2
    obtain ⟨hne,ht'⟩ := mem_erase.mp ht
    obtain ⟨⟨i',z⟩,hz,rfl⟩ := mem_image.mp ht'
    obtain ⟨hz,hi⟩ := mem_filter.mp hz
    change i' = i at hi
    subst i'
    have hm : z ∈ removedTips R i := by
      by_contra h
      have hn : leafId (i,z) ∉ R := fun hv => h (mem_filter.mpr ⟨mem_univ _,hv⟩)
      exact hne ((show mark R (i,z) = _ from ite_eq_right hn).trans (no_stem_tag R i hh _))
    have he : z = x := by
      by_contra h
      have h₂ := Finset.one_lt_card.mpr (show ∃ a ∈ removedTips R i, ∃ b ∈ removedTips R i,
        a ≠ b from ⟨_,hm,_,hx,h⟩)
      omega
    subst z
    exact card_pos.mpr ⟨(i,x),mem_filter.mpr ⟨mem_filter.mpr ⟨hz,u,rfl⟩,rfl⟩⟩
  next => omega

theorem root_lost_load (h : none ∉ fullTags R) : 0 < load R i :=
  card_pos.mpr ⟨_,mark_in R i (x:=.inr false) (fun hh =>
    h (mem_image.mpr ⟨_,mem_univ _,hh⟩))⟩

theorem unpaid_arm (hm : 4 ≤ m) (hl : 0 < load R i) :
    refund m R i + (m-1) ≤ 2*m*load R i := by
  by_cases hc : 0 < count R i
  · have := arm_margin m R i hm hc
    have := spike_le R i
    omega
  rw [no_deletion m R i (by omega) hm]
  have := Nat.le_mul_of_pos_right (2*m) hl
  omega

theorem weighted_arm (hm : 4 ≤ m) :
    refund m R i + (if i ∈ paidArms R A then m else 0) +
      (if i ∈ (touched A)ᶜ then (m-1)*isolated R else 0) ≤
      2*m*load R i + (localLeaves (Diagram.specials A) i).card := by
  by_cases h : i ∈ paidArms R A
  · have hn : i ∉ (touched A)ᶜ := by simpa using paid_sub R A h
    rw [ite_eq_left h,ite_eq_right hn,add_zero]
    by_cases hc : 0 < count R i
    · apply (arm_margin m R i hm hc).trans
      apply Nat.add_le_add_left
      by_cases hs : 0 < spike R i
      · exact (spike_le ..).trans (special_one R A i hs h)
      omega
    rw [no_deletion m R i (by omega) hm]
    have hl : 0 < load R i := (mem_filter.mp h).2.trans_le (card_le_card (pieces_sub R A i))
    have := Nat.le_mul_of_pos_right (2*m) hl
    omega
  rw [ite_eq_right h, add_zero]
  by_cases he : 0 < load R i
  · have := unpaid_arm m R i hm he
    unfold isolated
    split_ifs <;> simp <;> omega
  have hz := cheap_piece_count R i
  have hp : none ∈ fullTags R := by
    by_contra hh
    exact he (root_lost_load R i hh)
  rw [no_deletion m R i (by omega) hm]
  simp [isolated,hp]

theorem roots_paid (hm : 4 ≤ m) (h : 3 ≤ ((touched A)ᶜ : Finset (Arm d b)).card)
    (g : Diagram d b n) :
    (∑ j, refund m R j) + m*(paidArms R A).card + 2*m*isolated R ≤
      2*m*(tags R univ).card + (g.hubs A).card := by
  have he := sum_le_sum (s:=univ) (fun j _ => weighted_arm m R A j hm)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at he
  have h₁ := indicator' (paidArms R A) m
  have h₂ := indicator' (touched A)ᶜ ((m-1)*isolated R)
  rw [h₁,h₂,← mul_sum,sum_local] at he
  rw [← sum_pieces]
  have hc : 2*m*isolated R ≤ ((touched A)ᶜ : Finset (Arm d b)).card * ((m-1)*isolated R) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((show 2*m ≤ 3*(m-1) by omega).trans
      (Nat.mul_le_mul_right _ h))
  rw [mul_comm m]
  exact (Nat.add_le_add_left hc _).trans
    (he.trans (Nat.add_le_add_left (g.special_hubs A) _))

end
end Exchange
