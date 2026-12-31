import RP.SF167.PortMasks
import RP.SF167.PortFleet
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq D] [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {a : Mask D → D} {P F : Finset E} {fixed : Finset D}
    {B L S : Finset (Mask D)} {u θ : Mask D → ℚ} {τ h c : ℚ}


def prepaid (g : Net V E D) (P : Finset E) : Net V E D :=
  {g with cost := fun i => if i ∈ P then 0 else g.cost i
          nn := fun i => by split <;> first | exact le_rfl | exact g.nn _}

omit [Fintype D] [Fintype V] [DecidableEq V] in
omit [DecidableEq D] in
theorem after_price (g : Net V E D) (P F : Finset E) :
    (prepaid g P).bill F = g.bill (F \ P) := by
  rw [show F \ P = F.filter (· ∉ P) by ext; simp]
  simp [Net.bill,prepaid,sum_filter]

def netAward (θ : Mask D → ℚ) (τ : ℚ) (i : Mask D) := θ i - τ

end
end R67.Parcel
