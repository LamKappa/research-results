import RP.SF18.TierRank

namespace RSF.Tier
noncomputable section
open Finset Module Submodule Contacts
open scoped Classical
variable {I K R M N O : Type} [DecidableEq I] [DecidableEq K]
    [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
    [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]
    {v : I → M} {col : I → K} {A Z : Finset I} {D T B : Finset R} {lo hi : R → I}
    {w : I → ℚ} {m y : R → ℚ} [LinearOrder O] {ord : I → O}


def tag (Z : Finset I) (lo hi : R → I) (j : R) : ℚ :=
  (if lo j ∈ Z then 1 else 0) + if hi j ∈ Z then 1 else 0

def up (D : Finset R) (lo hi : R → I) (Z : Finset I) (t : ℚ) :=
  above (tag Z lo hi) D t

theorem on_top (D : Finset R) (lo hi : R → I) (Z : Finset I) :
    up (up D lo hi Z 2) lo hi Z 1 = up D lo hi Z 2 := by
  apply rows_all
  exact fun _ h => (by norm_num : (1:ℚ) ≤ 2).trans (mem_above.mp h).2

theorem up_again (D : Finset R) (lo hi : R → I) (Z : Finset I) (t u : ℚ)
    (h : t ≤ u) : up (up D lo hi Z t) lo hi Z u = up D lo hi Z u := by
  ext j
  simp only [up,mem_above]
  exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,h.trans hh.2⟩,hh.2⟩⟩

theorem cost_balance (B : Finset R) (lo hi : R → I) (Z : Finset I) :
    (B.filter (fun i => lo i ∉ Z)).card+(B.filter (fun i => hi i ∉ Z)).card+
    (up B lo hi Z 1).card+(up B lo hi Z 2).card=2*B.card := by
  let value (j : R) : ℕ :=
    (if lo j ∉ Z then 1 else 0)+(if hi j ∉ Z then 1 else 0)+
    (if 1 ≤ tag Z lo hi j then 1 else 0)+(if 2 ≤ tag Z lo hi j then 1 else 0)
  have he : (∑ j ∈ B, value j) = 2*B.card := by
    rw [show 2*B.card=∑ _j ∈ B,(2:ℕ) by simp [Nat.mul_comm]]
    apply sum_congr rfl
    intro j _
    by_cases h1 : lo j ∈ Z <;> by_cases h2 : hi j ∈ Z <;>
      norm_num [value,tag,h1,h2]
  simpa only [up,above,value,sum_add_distrib,sum_boole,Nat.cast_id] using he

theorem node_budget (h : B ⊆ D) (lo hi : R → I) (Z : Finset I) :
    (nodes B lo hi).card+(up B lo hi Z 1).card+(up B lo hi Z 2).card ≤
      (nodes D lo hi ∩ Z).card+2*B.card := by
  let S := B.filter (fun i => lo i ∉ Z)
  let T := B.filter (fun i => hi i ∉ Z)
  have hb : nodes B lo hi ⊆ (nodes D lo hi ∩ Z) ∪ (S.image lo ∪ T.image hi) := by
    intro i hi'
    obtain ⟨j,hj,rfl|rfl⟩ := member hi'
    · by_cases he : lo j ∈ Z
      · exact mem_union_left _ (mem_inter.mpr ⟨at_left _ _ (h hj),he⟩)
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨hj,he⟩,rfl⟩))
    by_cases he : hi j ∈ Z
    · exact mem_union_left _ (mem_inter.mpr ⟨at_right _ _ (h hj),he⟩)
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨hj,he⟩,rfl⟩))
  have h1 := (card_le_card hb).trans (card_union_le _ _)
  have h2 : (S.image lo ∪ T.image hi).card ≤ S.card+T.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have h3 : S.card+T.card+(up B lo hi Z 1).card+(up B lo hi Z 2).card=2*B.card :=
    cost_balance B lo hi Z
  omega

end
end RSF.Tier

