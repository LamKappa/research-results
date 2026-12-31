import DD.ThreeScalar
import DD.Triad
import DD.Group
/-! Equation (10), including the low-layer amount needed by long chains.
The whole branch intensity M may exceed that of the three tested labels. -/
namespace DD.Clock
open Finset DD.Price
noncomputable section
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V}
    {x : ι → ℝ} {A X : Finset V} {a b c : V}

theorem triple_main (v : Twig.Rates J G x A) (xa : X ⊆ A)
    (hx : 69/50 ≤ mu J G x X)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    ∃ y, Area 0 cut (fun t => avg J G x t A (clear {a,b,c}) - q t ^ 3) y ∧
      triplePay (mu J G x X) (three J G x a b c) ≤ y := by
  have aa := xa ha
  have ab := xa hb
  have ac := xa hc
  have h := v.toCover
  refine ⟨_,area_triple h aa ab ac,?_⟩
  have xyz : ({a,b,c} : Finset V) ⊆ X := by simp [insert_subset_iff,ha,hb,hc]
  have sub := xyz.trans xa
  have l := h.lower sub (insert_nonempty ..)
  have r := triple_mu_le h aa ab ac
  have m := h.mono xyz
  have n := (intensity_bounds h (insert_nonempty ..) sub).1
  have z := v.rows _ sub (insert_nonempty ..)
  have ss : 3 - mu J G x {a,b,c} + max 0 (2-mu J G x {a,b,c}) ≤ three J G x a b c := by
    rw [triple_count h aa ab ac]
    exact add_le_add le_rfl (max_le n (by linarith))
  apply le_trans (late_triple hx l r m ss)
  rw [mu_pair h aa ab,mu_pair h aa ac,mu_pair h ab ac,three]
  linarith only [triple_lower (pair_bounds h aa ab) (pair_bounds h aa ac) (pair_bounds h ab ac)]
end
end DD.Clock
