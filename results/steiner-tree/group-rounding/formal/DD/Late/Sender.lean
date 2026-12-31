import DD.Late.Caps
import DD.Late.Close
/-! A payment to a set of physically usable points. The relevant
direct leaf and the receiver need not have disjoint clock families. -/
namespace DD.Late
open Budget Finset Clock KSum Price Twig
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι} {B X : Finset V} {z : V} {k : ℕ}
    {g : Finset V → ℝ} {H l : ℝ}

def Supports (X : Finset V) (g : Finset V → ℝ) (z : V) (B : Finset V) (l : ℝ) :=
  ∀ S, z ∈ S → ¬ Disjoint B S → X ⊆ S ∨ l ≤ g S

theorem Supports.lower (support : Supports X g z B l) (safe : A.Saving g H)
    (hl : 0 < l) (sub : X ⊆ A.U) (ne : X.Nonempty) (n : ℕ) :
    outlook A 0 n B + totalCost A n z B - I (A.μ X) ≤ A.mass g l := by
  have c : 0 < A.μ X := zero_lt_one.trans_le (A.rates.toCover.lower sub ne)
  let F (t : ℝ) := A.mean t (fun S => missed z S * eligible A n B t S)
  let G (t : ℝ) := A.mean t (fun S => upto (g S) l)
  have joint : outlook A 0 n B + totalCost A n z B = late F := by
    rw [outlook,pv0,totalCost,← Lin.add]
    exact late_ext fun t _ => by rw [covariance];unfold F;ring
  have wf : ∀ t, dusk t → 0 ≤ F t := by
    intro t ht
    apply A.nn (ptime ht)
    intro S _
    exact mul_nonneg (by rw [missed];split <;> norm_num)
      (eligible_bounds _ _ _ (ptime ht) _).1
  have dom (t) (ht : dusk t) : F t ≤ G t + decay (A.μ X) t := by
    rw [←A.miss _ sub]
    unfold G F;rw [← Lin.add]
    apply A.lower (ptime ht)
    intro S _
    have e := (eligible_bounds A n B (ptime ht) S).2
    have ub := e.trans (live_nn ..).2
    have one : 0 ≤ unmarked X S := by rw [unmarked];split <;> norm_num
    have price := upto_nonneg (g S) l
    by_cases hit : z ∈ S
    · rw [missed,ite_eq_left hit,one_mul]
      by_cases dis : Disjoint B S
      · rw [live,clear,ite_eq_left dis] at e;linarith
      rcases support S hit dis with a|b
      · rw [unmarked,ite_eq_left a];linarith
      · rw [upto,ite_eq_left b];linarith
    · rw [missed,ite_eq_right hit,zero_mul];exact add_nonneg price one
  have unit := I_formula c
  have ok : upto (g ∅) l = 0 := by rw [safe.zero,upto,ite_eq_right hl.not_ge]
  have property := evaluate A.rates.toCover (Subset.refl _) (q:=fun S => upto (g S) l)
    ok Price.cut
  have major := property.add unit
  rw [joint,←late_price unit]
  change late F - late (decay (A.μ X)) ≤ late G
  rw [sub_le_iff_le_add,←Lin.add,←sub_nonneg,←map_sub]
  refine pm.positive major ?_
  intro t ht
  exact ⟨sub_nonneg.mpr (dom _ ht),sub_le_self _ (wf _ ht)⟩

theorem clipping {m gross claim due cap act : ℝ}
    (m0 : 0 ≤ gross) (a : 0 ≤ act) (b : 0 ≤ claim)
    (cash : claim ≤ due/3) (c : claim ≤ both)
    (upper : gross + δ + claim ≤ reserve)
    (fee : gross + δ + due - I m ≤ act)
    (price : cap = min (allocation m) act) :
    max 0 (δ-I m)+max 0 (claim-Δ m/3)+max 0 (gross-Δ m) ≤ cap := by
  rw [price,allocation]
  rcases le_total (I m) δ with u|u
  · rw [Δ,max_eq_left (sub_nonpos.mpr u),zero_div,sub_zero,sub_zero,
      max_eq_right b,max_eq_right m0,max_eq_right (sub_nonneg.mpr u)]
    exact le_min (le_max_of_le_right (le_max_of_le_left (by linarith))) (by linarith)
  rw [Δ,max_eq_right (sub_nonneg.mpr u),max_eq_left (sub_nonpos.mpr u),zero_add]
  rcases max_choice 0 (gross-(I m-δ)) with h|h
  · rw [h,add_zero]
    refine le_min (max_le_max le_rfl (le_max_of_le_right (by linarith))) ?_
    exact max_le a (by linarith)
  · rw [h]
    rcases max_choice 0 (claim-(I m-δ)/3) with f|f <;> rw [f] <;>
      exact le_min (le_max_of_le_right (le_max_of_le_left (by linarith))) (by linarith)

theorem Supports.grant (support : Supports X g z B l) (safe : A.Saving g H)
    (hl : 0 < l) (sub : X ⊆ A.U) (ne : X.Nonempty) (hz : z ∈ A.U)
    (hs : shape k) (bs : B ⊆ A.U) (be : B.Nonempty) :
    max 0 (δ-I (A.μ X)) + max 0 (interference A k z B - Δ (A.μ X)/3) +
      max 0 (more A 0 k B - Δ (A.μ X)) ≤ A.cutback g (allocation (A.μ X)) l := by
  have e := support.lower safe hl sub ne k
  have c := budget_ceiling hs hz B
  have f : more A 0 k B + δ = outlook A 0 k B := by
    rw [more,ite_eq_left be,pv_p0,sub_add_cancel]
  exact clipping (m:=A.μ X) (more_nn (by rcases hs with rfl|rfl <;> decide) 0 bs)
    (safe.bound hl).1 (costs hz k B).1 (costs hz k B).2 (bound_interest hs hz bs)
    (by rw [f];exact c) (by rw [f];exact e) rfl
end
end DD.Late
