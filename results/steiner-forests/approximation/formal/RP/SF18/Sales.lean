import RP.SF18.Dictionary
import RP.Relay.Execute
namespace RSF
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D}

abbrev Sale (E D : Type) := Relay.Trade (Mask D) (Bid E D)

namespace Net

structure Proper (g : Net V E D) (P : Finset E) (h : History E) (x : Sale E D) : Prop where
  names : x.names = x.actual.claim
  value : x.cost = g.bill x.actual.buy
  priced : x.names ⊆ g.labels P h
  used : x.names.Nonempty
  actual : Bid.certified g P x.actual

end Net

namespace Sale

def exportBook (S : Finset E) (xs : List (Sale E D)) (R : ℕ) : Market E D where
  stop := S
  count := xs.length
  bid i := (xs.get i).actual
  mass _ := 1/R
  nn _ := by positivity

variable {S : Finset E} {xs : List (Sale E D)} {R : ℕ}
    (ok : ∀ x ∈ xs, g.Proper P h x)

include ok
theorem value :
    (exportBook S xs R).C g = Relay.totalCost xs / R := by
  rw [Relay.totalCost,← Net.sum_get,div_eq_mul_inv,Finset.sum_mul]
  change (∑ i, 1/(R:ℚ)*g.bill (xs.get i).actual.buy) = _
  exact sum_congr rfl fun i _ => by rw [(ok _ (xs.get_mem i)).value]; ring

theorem count (j : Mask D) :
    (exportBook S xs R).v j = Relay.Desk.asked j xs / R := by
  rw [Relay.Desk.asked,← Net.sum_get,div_eq_mul_inv,Finset.sum_mul]
  change (∑ i, if j ∈ (xs.get i).actual.claim then 1/(R:ℚ) else 0) = _
  apply sum_congr rfl
  intro i _
  rw [(ok _ (xs.get_mem i)).names]
  split <;> simp [one_div]

theorem gain (w : Mask D → ℚ) :
    (exportBook S xs R).earned w = Relay.totalRefund w xs / R := by
  unfold Market.earned Market.v
  rw [←Bid.ledger_sum,Relay.totalRefund,← Net.sum_get,div_eq_mul_inv,Finset.sum_mul]
  change (∑ i, 1/(R:ℚ)*∑ j ∈ (xs.get i).actual.claim,w j) = _
  apply sum_congr rfl
  intro i _
  rw [Relay.Desk.share,(ok _ (xs.get_mem i)).names]
  ring

theorem valid (hh : g.Progress P g.cost h)
    (hst : g.completes P S ∧ g.bill S ≤ 2*g.volume h P) (hr : 0 < R)
    (hm : ∀ i ∈ g.labels P h, Relay.Desk.asked i xs ≤ R)
    (hs : Relay.p*(Relay.totalCost xs/R) ≤ Relay.J*g.volume h P) :
    (exportBook S xs R).Local g P (g.publicTime P h) (g.volume h P) := by
  have hR : (1:ℚ) ≤ R := by exact_mod_cast hr
  refine ⟨hst.1,hst.2,fun i => (ok _ (xs.get_mem i)).actual,?_,?_,?_,?_,?_⟩
  · intro i hi
    have hh' := ok _ (xs.get_mem i)
    exact g.label_ne hh (hh'.priced (hh'.names.symm ▸ hi)) rfl
  · intro i
    have hh' := ok _ (xs.get_mem i)
    obtain ⟨j,hj⟩ := hh'.used
    exact ⟨j,hh'.names ▸ hj,Net.exposure_iff.mpr (hh'.priced hj)⟩
  · intro _
    exact (div_le_one (by exact_mod_cast hr : 0 < (R:ℚ))).mpr hR
  · intro i
    rw [count ok,div_le_one (by exact_mod_cast hr : 0 < (R:ℚ))]
    by_cases hi : i ∈ g.labels P h
    · exact hm i hi
    rw [Relay.Desk.asked,←Net.sum_get,sum_eq_zero]
    · exact Nat.cast_nonneg R
    · intro j _
      exact ite_eq_right (fun h' => hi ((ok _ (xs.get_mem j)).priced h'))
  · rw [value ok]
    change p*_ ≤ p*r*_ at hs
    rwa [J_eq]

end Sale
end
end RSF
