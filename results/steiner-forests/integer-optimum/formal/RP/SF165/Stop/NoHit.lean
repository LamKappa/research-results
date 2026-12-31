import RP.SF165.Stop.Probe

/-! A failed call supports the entire comparison list, even though
only polynomially many printed band entries were inspected. -/

namespace R65.Stop.Leaf
noncomputable section
open Finset R67 R67.Net R67.Net.Band
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F : Finset E} {S B U : Finset V} {x y : V}
    {p q : V → ℚ} {M : Finset (E ⊕ V)} {Z : Finset (V ⊕ V)}

variable [QCode V] [QCode E] {k : ℕ} {fee : ℚ}

theorem test_bound (hp : ∀ v, 0 ≤ p v)
    (hq : ∀ v ∈ S, q v ≤ p v) (hpos : ∀ v ∈ S, 0 < p v)
    (hk : Enough shifts k) (he : test g N S p q x fee k = ∅)
    (hf : F ⊆ N) (hB : B ⊆ S) (hw : ∀ v ∈ B, g.walk F x v) (hc : 0 ≤ fee) :
    (∑ v ∈ B, q v) ≤ g.bill F + fee + 4*Δ*(∑ v ∈ B, p v) := by
  rcases B.eq_empty_or_nonempty with hem|hne
  · rw [hem,sum_empty,sum_empty,mul_zero,add_zero]
    exact add_nonneg (g.bill_nn _) hc
  obtain ⟨u,hu,hmax⟩ := exists_max_image B p hne
  let A := under (pay p S) (.inr u)
  let label := Desk.labels (pay p S) A.card A
  obtain ⟨m,hm,havg⟩ := shift_average p B (fun v => label (.inr v))
  let i : Desk.Test (V ⊕ V) := (.inr u,⟨m,hm⟩)
  let R := keep B (fun v => label (.inr v)) m
  have hr : R ⊆ B := filter_subset _ _
  have hz : leaves R ⊆ Desk.area (pay p S) i := by
    intro z hz
    obtain ⟨w,hw',rfl⟩ := mem_map.mp hz
    have hw₀ := hr hw'
    have hw₁ := hB hw₀
    have hh : Sum.inr w ∈ A := by
      apply mem_filter.mpr
      rw [pay_eq hw₁,pay_eq (hB hu)]
      exact ⟨mem_univ _,hpos _ hw₁,hmax _ hw₀⟩
    exact mem_filter.mpr ⟨hh,(mem_filter.mp hw').2⟩
  have hl := failed_at hp hq hk he i (hr.trans hB) hz hf (fun _ hv => hw _ (hr hv))
  have hd : ∑ v ∈ B \ R, q v ≤ ∑ v ∈ B \ R, p v :=
    sum_le_sum fun _ hv => hq _ (hB (mem_sdiff.mp hv).1)
  rw [sum_sdiff_eq_sub hr,sum_sdiff_eq_sub hr] at hd
  have hm' : (∑ v ∈ R, p v) ≤ ∑ v ∈ B, p v := value_mono hp hr
  change (1-Δ)*(∑ v ∈ B, p v) ≤ ∑ v ∈ R, p v at havg
  unfold Δ at *
  linarith only [havg,hl,hd,hm']

end
end R65.Stop.Leaf
