import RP.SF167.Narrow
import RP.SF167.MarketGrid
namespace R67
/-- One layer of constant multipliers suffices for the explicit LP.
This common multiple need not be minimal. -/
def layer : ℕ := 105822121208966277328125000000000000000000

lemma fixed_prices :
    Narrow layer 2 k ∧ Narrow layer 2 haltWeight ∧ Narrow layer 2 (2*u) ∧
    Narrow layer 2 (quoteSlack*k) ∧ Narrow layer 2 (-J) ∧ Narrow layer 2 compErr := by
  have build (x : ℚ) (z : ℤ) (hx : x * layer = z) (hb : |x| ≤ 2) : Narrow layer 2 x :=
    ⟨⟨z,hx⟩,hb⟩
  refine ⟨build _ (38329782441097643722455490335897900000000) ?_ ?_, build _ (42621375115900631750000000000000000000000) ?_ ?_,
    build _ (134984677535737267211339019328204200000000) ?_ ?_,build _ (3449680419698787935020994130230811) ?_ ?_,
    build _ (-94986622630505347046284171500000000000000) ?_ ?_,build _ (105822121208966277328125000000000000) ?_ ?_⟩ <;>
    norm_num [layer,haltWeight,Δ,k,u,z,J,compErr,ε,quoteSlack]
end R67
