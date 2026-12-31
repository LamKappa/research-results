import RP.SF167.Dial
import RP.SF167.BandGap
/-! The high-side nonempty-layer construction, parameterized by the
spacing required by the lower-side price and incidence equations. -/
namespace R67.Parcel.Bucket
noncomputable section
open Finset Net
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ} {C : Dial}


structure Scale (C : Dial) (p : V → ℚ) (S : Finset V) (j : V → ℕ) : Prop where
  pos : ∀ v ∈ S, 0 < p v
  order : ∀ v ∈ S, ∀ w ∈ S, j v < j w → p v ≤ p w
  one : ∀ v ∈ S, ∀ w ∈ S, j v = j w → p v ≤ (gap C) * p w
  two : ∀ v ∈ S, ∀ w ∈ S, j v + 2 ≤ j w → (gap C) * p v ≤ p w

omit [DecidableEq V] in
theorem Scale.sub {j : V → ℕ} (h : Scale C p S j) (hs : T ⊆ S) : Scale C p T j :=
  ⟨fun _ hv => h.pos _ (hs hv),
   fun _ hv _ hw => h.order _ (hs hv) _ (hs hw),
   fun _ hv _ hw => h.one _ (hs hv) _ (hs hw),
   fun _ hv _ hw => h.two _ (hs hv) _ (hs hw)⟩

end
end R67.Parcel.Bucket
