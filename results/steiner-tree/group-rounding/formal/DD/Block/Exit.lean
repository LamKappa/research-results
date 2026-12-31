import DD.Weave.Exit
import DD.Weave.Closure
import DD.Block.Branch
import DD.Weave.Base
import DD.Block.Buffer
namespace DD.Block
open Price Clock Budget Twig Early Weave Reduce Finset KSum
noncomputable section
variable {V ι : Type} [DecidableEq V]
  {t : BTree V} {R w b d : ℝ} {S : Finset V}
  {A : World V ι} {f : Finset V → ℝ}

theorem rescue (x : Branch.Solid ⟨t,w⟩ R S d) (v : V) (b : ℝ) :
    d ≤ relief R t w v b S := by
  have a : ((Twig.table R S t).edge w).o ≤ (quote S t w).paid-d := x.open_le
  rw [relief,le_sub_comm,due,out]
  have k : (quote S t w).paid + closeCost t w v b S - d =
      (quote S t w).paid-d + closeCost t w v b S := by ring
  rw [k,closeCost]
  by_cases e : v ∈ S
  · apply (min_le_right ..).trans
    simpa [fee,e,missed,clear] using a
  by_cases y : t.rep ∈ S
  · apply (min_le_right ..).trans
    simpa [fee,e,y,missed,clear] using (add_le_add a (le_refl b))
  simp only [fee,e,not_false_eq_true,ite_false,clear,disjoint_insert_left,
    disjoint_singleton_left,y,and_self,ite_true,missed,Y,one_mul,sub_zero,mul_one,
    sub_sub_cancel]
  rw [←min_add_add_left,min_comm ((Twig.table R S t).edge w).c]
  exact min_le_min (add_le_add a le_rfl) (x.close_le y)

theorem recovery (A : World V ι) (g : Branch.Gain ⟨t,w⟩ R f) (v : V) (b : ℝ) :
    A.first f ≤ A.first (relief R t w v b) :=
  A.day_le fun S _ => rescue (g S) v b

theorem surcharge (h : A.Region t) (m : Inner t) (nw : 0 ≤ w) :
    pending ⟨t,w⟩ 0 ≤ if Late.cherry t then Late.near t w/100 else 0 := by
  have nn := Late.leg_nn h.legal nw
  rw [pending]
  by_cases y : Late.cherry t
  · simp only [y,not_true_eq_false,and_false,ite_false,ite_true,
      cushion,Branch.length,Branch.x,penny, Nat.cast_zero]
    rw [Late.near] at nn ⊢;linarith
  · rw [ite_eq_left ⟨rfl,(Late.inner_iff _).mpr m,y⟩,ite_eq_right y]
end
end DD.Block
