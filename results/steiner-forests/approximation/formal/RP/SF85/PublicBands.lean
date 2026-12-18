import RP.SF85.PublicSpacing
namespace R85.Parcel.Bucket
noncomputable section
open Finset Net
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ} {C : Dial}


def Far (C : Dial) (p : V → ℚ) (L H : Finset V) :=
  Disjoint L H ∧ ∀ x ∈ L, ∀ y ∈ H, (gap C)*p x ≤ p y

omit [DecidableEq V] in
theorem Far.price (h : Far C p L H) (hp : ∀ v ∈ H, 0 < p v) (hy : y ∈ H) :
    (gap C) * peak p L ≤ p y := by
  have hcap : peak p L ≤ p y/(gap C) :=
    peak_le (div_nonneg (hp _ hy).le (gap_pos C).le) (fun v hv =>
      (le_div_iff₀ (gap_pos C)).mpr (by rw [mul_comm]; exact h.2 _ hv _ hy))
  rw [mul_comm]
  exact (le_div_iff₀ (gap_pos C)).mp hcap


def ratio (C : Dial) := gap C ^ (2*shifts+1)
theorem ratio_pos (C : Dial) : 0 < ratio C := pow_pos (gap_pos _) _

structure Stride (C : Dial) (p : V → ℚ) (L H : Finset V) : Prop where
  dist : Far C p L H
  pos : ∀ v ∈ H, 0 < p v
  within : ∀ v ∈ H, peak p H ≤ ratio C * p v

end
end R85.Parcel.Bucket

