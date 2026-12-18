import RP.Pool.Pressure
namespace Rates
open Finset
namespace Pool
variable {I : Type} [DecidableEq I] {A B S : Finset I} {i j : I}
    {b : Pool I}

variable (hb : b.Sound)
include hb
theorem Sound.nn (i : I) (S : Finset I) : 0 ≤ b.charge S i :=
  sum_nonneg fun j hj => mul_nonneg (b.available_nn _ _) (hb.positive j (mem_filter.mp hj).1).le

theorem Sound.cost (hi : i ∈ b.keys) (S : Finset I) : 0 ≤ b.load S i :=
  div_nonneg (hb.nn i S) (hb.positive _ hi).le

theorem Sound.grows (hab : A ⊆ B) (hi : i ∈ b.keys) :
    b.load B i ≤ b.load A i :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (b.antitone hab j) (hb.positive j (mem_filter.mp hj).1).le)
    (hb.positive _ hi).le

theorem Sound.subset (hs : S ⊆ b.eligible)
    (hc : ∀ i ∈ S,b.load S i ≤ b.budget i) (n : ℕ) :
    S ⊆ b.loop b.eligible n := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    intro j hj
    exact mem_filter.mpr ⟨ih hj,(hb.grows ih (hb.sub (hs hj))).trans (hc _ hj)⟩

theorem Sound.greatest (hs : S ⊆ b.eligible) (hc : ∀ i ∈ S,b.load S i ≤ b.budget i) :
    S ⊆ b.active := hb.subset hs hc _

theorem Sound.exact (hi : i ∈ b.eligible) :
    i ∈ b.active ↔ b.load b.active i ≤ b.budget i := by
  refine ⟨b.stays,fun he => ?_⟩
  have hs : insert i b.active ⊆ b.eligible := insert_subset hi b.active_sub
  have ha : insert i b.active ⊆ b.active := by
    apply hb.greatest hs
    intro j hj
    refine (hb.grows (subset_insert ..) (hb.sub (hs hj))).trans ?_
    rcases mem_insert.mp hj with rfl|h
    · exact he
    exact b.stays h
  exact ha (mem_insert_self ..)

theorem Sound.refused (hi : i ∈ b.eligible) (hx : i ∉ b.active) :
    b.budget i < b.load b.active i :=
  lt_of_not_ge fun hh => hx ((hb.exact hi).mpr hh)

omit hb in
/-- Allows any order of deletions, single or simultaneous. -/
inductive Trail (b : Pool I) : Finset I → Prop where
  | init : Trail b b.eligible
  | drop {S T : Finset I} : Trail b S → T ⊆ S →
      (∀ i ∈ S \ T,b.budget i < b.load S i) → Trail b T

theorem Trail.preserves (ht : b.Trail S) : b.active ⊆ S ∧ S ⊆ b.eligible := by
  induction ht with
  | init => exact ⟨b.active_sub,Subset.rfl⟩
  | @drop S T _ hs hh ih =>
    refine ⟨?_,hs.trans ih.2⟩
    intro j hj
    by_contra hn
    have h1 := hh j (mem_sdiff.mpr ⟨ih.1 hj,hn⟩)
    exact h1.not_ge ((hb.grows ih.1 (hb.sub (b.active_sub hj))).trans (b.stays hj))

theorem Trail.same (ht : b.Trail S) (hz : b.step S=S) : b.active=S := by
  obtain ⟨h₁,h₂⟩ := ht.preserves hb
  exact Subset.antisymm h₁ (hb.greatest h₂ fun j hj =>
    (mem_filter.mp (show j ∈ b.step S from hz.symm ▸ hj)).2)
end Pool
end Rates
