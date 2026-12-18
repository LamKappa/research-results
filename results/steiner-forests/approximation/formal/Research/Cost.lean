import Research.Graph
import Init.Omega

namespace Research

/-- A finite list of billable physical IDs, with each listed ID occurring once. -/
structure BillingUniverse (E : Type _) where
  ids : List E
  nodup : ids.Nodup

private def costOn (weight : E → Nat) (active : EdgeSet E) : List E → Nat
  | [] => 0
  | e :: es => (if active e then weight e else 0) + costOn weight active es

def BillingUniverse.cost (billing : BillingUniverse E) (weight : E → Nat)
    (active : EdgeSet E) : Nat :=
  costOn weight active billing.ids

private theorem costOn_union_add_inter (weight : E → Nat) (a b : EdgeSet E) (ids : List E) :
    costOn weight (a.union b) ids + costOn weight (a.inter b) ids =
      costOn weight a ids + costOn weight b ids := by
  induction ids with
  | nil => rfl
  | cons e es ih =>
    cases ha : a e <;> cases hb : b e <;>
      simp [costOn, EdgeSet.union, EdgeSet.inter, ha, hb] <;> omega

theorem BillingUniverse.cost_union_add_inter (billing : BillingUniverse E)
    (weight : E → Nat) (a b : EdgeSet E) :
    billing.cost weight (a.union b) + billing.cost weight (a.inter b) =
      billing.cost weight a + billing.cost weight b :=
  costOn_union_add_inter weight a b billing.ids

theorem BillingUniverse.cost_union_le (billing : BillingUniverse E)
    (weight : E → Nat) (a b : EdgeSet E) :
    billing.cost weight (a.union b) ≤ billing.cost weight a + billing.cost weight b := by
  have balance := billing.cost_union_add_inter weight a b
  omega

end Research
