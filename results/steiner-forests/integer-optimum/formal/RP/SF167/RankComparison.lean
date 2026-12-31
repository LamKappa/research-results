import RP.SF167.Saturation
import RP.SF167.Measurement

namespace R67.Pricing
noncomputable section
open Finset Guard
open scoped Classical

variable {V E D : Type} [DecidableEq E] [DecidableEq D]
    [QCode D] [QCode E] [QCode V] [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {hp : (g.labels P h).Nonempty} {s : Mask D → ℚ}
    {v : E → Mask D} {i : E} {S : Finset (Mask D)} {Q : Finset D}

/-- Failure of the observable bounded-rank search already pays for
the designated directions, in the same real support in which each
non-designated double crossing saves one edge. -/
theorem upgrade (hh : g.Progress P g.cost h) (he : rankSearch g P h hp s = none)
    (hm : g.Minimal P F) (hr : g.Routing P F v) (hi : i ∈ F)
    (hs : targets v F i S) (hQ : faithful (clip Q) (Space (v i) S))
    (pub : insert (v i) S ⊆ g.labels P h) (low : dim (Space (v i) S) ≤ 3) :
    ∃ (R : Finset D) (M : Finset E), Q ⊆ R ∧ R.card ≤ Q.card+18*S.card ∧
       M ⊆ pool R F v ∧ (∑ j ∈ insert (v i) S,(desk g P h hp).award s j) ≤ p*g.bill M ∧
       ∀ e ∈ F, ∀ e' ∈ F, v e+v e'=v i →
          (e ∈ M ∨ e' ∈ M) ∧ (e ∈ M → e' ∈ M → matchLabel (v i) S (v e)) := by
  obtain ⟨R,b,h₁,h₂,hb,_,hc,_,hsub,hall⟩ := measured hm hr hi hs hQ
  refine ⟨R,b.buy,h₁,h₂,hsub,?_,hall⟩
  have hs' : b.claim ⊆ g.labels P h := hb.symm ▸ pub
  have hk : dim (rows id b.claim) ≤ 3 := by rw [hb,rows_insert];exact low
  rw [←hb]
  exact rank_miss hh he hc hs' hk

/-- The variable one-column comparison has no support-size hypothesis. -/
theorem single_mask (hh : g.Progress P g.cost h) (he : rankSearch g P h hp s = none)
    (hr : g.Routing P F v) {u : Mask D} (hu : u ∈ g.labels P h)
    (m : Mask D) (hit : pair u m ≠ 0) :
    (desk g P h hp).award s u ≤ p*g.bill (Net.support F v m) := by
  let b : Bid E D := ⟨Net.support F v m,{m},{u}⟩
  have hc : Bid.certified g P b := by
    refine ⟨fun z hz => ?_,?_⟩
    · rw [show z = m from mem_singleton.mp hz]
      exact g.support_join hr _
    intro x hx h0
    change x ∈ rows id {u} at hx
    rw [Binary.singleton] at hx
    rcases Binary.unique_span hx with he|he
    · exact he
    subst x
    exact (hit (congrFun h0 ⟨m,mem_singleton_self m⟩)).elim
  have hk : dim (rows id b.claim) ≤ 3 :=
    (dim_rows_le ..).trans (by simp [b])
  have ht := rank_miss hh he hc (singleton_subset_iff.mpr hu) hk
  simpa only [b,sum_singleton] using ht

end
end R67.Pricing
