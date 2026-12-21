import Word3.StreamRates

/-! Finite compact coordinate systems for the chosen main-line tables.
    All equivalences are chosen once, independently of d, e and the data.
    The executable code contains only finite integer tables from these choices. -/

set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

namespace Word3.Stream.Rates
open Word3.Orbit Word3.Transform Word3.Dims

variable {κ p m k i j a b c o : ℕ} [Fact p.Prime]

abbrev Coding (p m k i j a b c o : ℕ) [NeZero p] :=
  Labels k i j a b c o (Head p (25*m)) (Leaf p (25*m)) (Full p (25*m))
    (Rest p (25*m)) (Band p (25*m)) (BandFreq p (25*m)) (Label (25*m)) (Label (25*m))

theorem band_le (p k : ℕ) [NeZero p] :
    Fintype.card (Band p k) ≤ Fintype.card (BandFreq p k) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,ZMod.card]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (width_lt p).1 _) (Nat.pow_le_pow_left (width_lt p).1 _)

omit [Fact p.Prime] in
theorem between {H A B C : Type} [Fintype H] [Fintype A] [Fintype B] [Fintype C]
    (h : Fintype.card B ≤ Fintype.card C) (k : ℕ) :
    Fintype.card (FirstAxis k H A B) ≤ Fintype.card (FirstAxis k H A C) ∧
    Fintype.card (SecondAxis k H B A) ≤ Fintype.card (SecondAxis k H C A) := by
  simp only [FirstAxis,SecondAxis,Blocks.L,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
  exact ⟨Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _,
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)) _⟩

theorem coding_exists (p m k : ℕ) [Fact p.Prime] :
    ∃ i j a b c o, Nonempty (Coding p m k i j a b c o) := by
  let H := Head p (25*m)
  let A := Leaf p (25*m)
  let B := Full p (25*m)
  let C := Rest p (25*m)
  let D := Band p (25*m)
  let E := BandFreq p (25*m)
  let W := Label (25*m)
  refine ⟨Fintype.card (FirstAxis k H A D), Fintype.card (SecondAxis k B D W),
    Fintype.card (FirstAxis k H A E), Fintype.card (SecondAxis k B E W),
    Fintype.card (LastAxis k H C W), Fintype.card (LastAxis k H C W), ⟨?_⟩⟩
  exact ⟨Fintype.equivFin _, Fintype.equivFin _, Fintype.equivFin _, Fintype.equivFin _,
    Fintype.equivFin _, Fintype.equivFin _,
    (between (H := H) (A := A) (band_le _ _) k).1,
    (between (H := B) (A := W) (band_le _ _) k).2, le_rfl⟩

omit [Fact p.Prime] in
theorem axis_large {H A B : Type} [Fintype H] [Fintype A] [Fintype B]
    (h : 1 < Fintype.card H) (hA : 0 < Fintype.card A) (hB : 0 < Fintype.card B)
    (hk : 0 < k) (e : FirstAxis k H A B ≃ Fin a) : 1 < a := by
  have he := Fintype.card_congr e
  simp only [FirstAxis,Blocks.L,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] at he
  rw [← he]
  exact Nat.one_lt_pow hk.ne' (h.trans_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos hA hB)))

theorem shape_limits (cfg : Scale.Settings κ p m k) (L : Coding p m k i j a b c o) :
    1 < a ∧ 1 < b ∧ 1 < c ∧ 0 < i ∧ 0 < j ∧ 0 < o ∧
    a ≤ Limit p m k ∧ b ≤ Limit p m k ∧ c ≤ Limit p m k := by
  have hprime := cfg.psize
  have hp : 4 < p := by omega
  have hmul := cfg.mpos
  have hH : 1 < Fintype.card (Head p (25*m)) :=
    (Nat.one_lt_pow (show 242560*(25*m) ≠ 0 by omega) (by decide : 1 < (2:ℕ))).trans_le
      (slice_card hp _).1
  have hA : 0 < Fintype.card (Leaf p (25*m)) := Fintype.card_pos
  have hB : 1 < Fintype.card (Full p (25*m)) := by
    rw [Fintype.card_prod]
    exact hH.trans_le (Nat.le_mul_of_pos_right _ hA)
  have hD : 0 < Fintype.card (Band p (25*m)) := Fintype.card_pos
  have hE := hD.trans_le (band_le _ _)
  have hW : 0 < Fintype.card (Label (25*m)) := Fintype.card_pos
  have hC : 0 < Fintype.card (Rest p (25*m)) := by
    rw [Fintype.card_fin,repMax]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (Nat.pow_pos (by decide))
  obtain ⟨h₁,h₃,h₂⟩ := Core.sizes (dims hp (25*m))
  exact ⟨axis_large hH hA hE cfg.chosen L.midA,
    axis_large hB hE hW cfg.chosen L.midB,axis_large hH hC hW cfg.chosen L.midC,
    (axis_large hH hA hD cfg.chosen L.srcA).trans' (by decide : 0 < 1),
    (axis_large hB hD hW cfg.chosen L.srcB).trans' (by decide : 0 < 1),
    (axis_large hH hC hW cfg.chosen L.dst).trans' (by decide : 0 < 1),
    axis_bound L.midA h₁,axis_bound L.midB h₂,axis_bound L.midC h₃⟩

end Word3.Stream.Rates
