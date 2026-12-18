import RP.SF85.EraAmounts
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}


def owners (g : Net V E D) (P F : Finset E) (σ : Mask D) :=
  (univ.filter fun d => σ d ≠ 0).image (g.target P F)
def traffic (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :=
  (g.active r.old).filter fun U => J ∈ owners g P F (word g U)
def count (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :=
  (traffic g P F r J).card
def load (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  ∑ r ∈ T, (count g P F r J:ℚ)*r.len
def age (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  ∑ r ∈ T with 0 < count g P F r J, r.len

theorem owner_iff : J ∈ owners g P F σ ↔ ∃ d, σ d ≠ 0 ∧ g.target P F d=J := by
  simp [owners]

theorem owner_row :
    U ∈ traffic g P F r J ↔
    ∃ d, g.target P F d=J ∧ waits g r d ∧ U ∈ positions g r d := by
  constructor
  · intro hu
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    obtain ⟨d,hd,he⟩ := owner_iff.mp h2
    exact ⟨d,he,(on_row h1).mp hd⟩
  · rintro ⟨d,he,hw,h⟩
    obtain ⟨h1,h2⟩ := at_site hw h
    exact mem_filter.mpr ⟨h1,owner_iff.mpr ⟨d,h2,he⟩⟩

theorem positions_of_demand (hd : waits g r d) :
    positions g r d ⊆ traffic g P F r (g.target P F d) :=
  fun _ h => owner_row.mpr ⟨d,rfl,hd,h⟩

theorem occupied_iff : 0 < count g P F r J ↔
    ∃ d, g.target P F d=J ∧ waits g r d := by
  constructor
  · intro h
    obtain ⟨U,hu⟩ := card_pos.mp h
    obtain ⟨d,h1,h2,_⟩ := owner_row.mp hu
    exact ⟨d,h1,h2⟩
  · rintro ⟨d,rfl,h⟩
    have h0 := card_le_card (positions_of_demand (P:=P) (F:=F) h)
    rw [two_positions h] at h0
    exact lt_of_lt_of_le (by decide : 0 < 2) h0

theorem occupied_two (h : 0 < count g P F r J) : 2 ≤ count g P F r J := by
  obtain ⟨d,rfl,hd⟩ := occupied_iff.mp h
  exact (two_positions hd).symm.trans_le (card_le_card (positions_of_demand hd))

omit [Fintype D] in
theorem parent_part (hu : U ∈ g.active r.old) : U ∈ g.parts r.old := (mem_filter.mp hu).1

theorem count_mono (h : r.old ⊆ q.old) :
    count g P F q J ≤ count g P F r J := by
  have one (U) (hu : U ∈ traffic g P F q J) :
      ∃ B ∈ traffic g P F r J, B ⊆ U := by
    obtain ⟨d,he,h1,h2⟩ := owner_row.mp hu
    obtain ⟨B,hB,hsub⟩ := has_prior h h2
    exact ⟨B,owner_row.mpr ⟨d,he,prior_wait h h1,hB⟩,hsub⟩
  choose! f hf using one
  have hle : (traffic g P F q J).image f ⊆ traffic g P F r J := by
    intro B hB
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hB
    exact (hf U hu).1
  have hi : Set.InjOn f (traffic g P F q J) := by
    intro U hu W hw he
    obtain ⟨x,hx⟩ := g.nonempty_part (parent_part (mem_filter.mp (hf U hu).1).1)
    have h1 := (hf U hu).2 hx
    have h2 := (hf W hw).2 (he ▸ hx)
    exact ((g.eq_of_in_part (parent_part (mem_filter.mp hu).1) x).mp h1).trans
      ((g.eq_of_in_part (parent_part (mem_filter.mp hw).1) x).mp h2).symm
  exact (card_image_of_injOn hi).symm.trans_le (card_le_card hle)

theorem two_age (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :
    2*age g P F T J ≤ load g P F T J := by
  rw [age,load,sum_filter,mul_sum]
  apply sum_le_sum
  intro r _
  split
  next h =>
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast occupied_two h) r.pos.le
  next =>
    rw [mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) r.pos.le

end Era
end
end R85

