import Candidate.Offline2087.ComponentTax

namespace Offline2087.Tax
open OnlineRTSP OnlineRTSP.Network Price
variable {V : Type} [DecidableEq V] {vs roots : List V} {r : V}
    {l : Graph V} {E L : Edge V → Rat} {X : V → Location} {j : Nat}

omit [DecidableEq V] in
theorem fee_nn (d : Data vs roots l E L X) (hj : j<3) (e : Edge V) (m : e ∈ l) (a : V) :
    0 ≤ portFee E L (EU X j) (LU X j) e a := by
  have e₀ := Rat.mul_nonneg (d.en e m) (eu_nn X hj a)
  have l₀ := Rat.mul_nonneg (d.ln e m) (lu_nn X hj a)
  unfold portFee;grind

theorem both_ends (d : Data vs roots l E L X) (hj : j<3) (p : Marking V)
    (nd : p.free.Nodup) (e : Edge V) (m : e ∈ l) :
    sumOn p.free (fun a => fromSide (isClass p a) E L (EU X j) (LU X j) e)
      ≤ gate p e (edgeFee E L (EU X j) (LU X j) e) := by
  let u := portFee E L (EU X j) (LU X j) e
  have nn : ∀ a, 0 ≤ u a := fee_nn d hj e m
  by_cases eq : p.label e.1 = p.label e.2
  · simp only [gate,fromSide,isClass,eq,ite_true,all_zero]
    exact Rat.le_refl
  · have a (k : V) :
        fromSide (isClass p k) E L (EU X j) (LU X j) e ≤
          (if p.label e.1=k then u e.1 else 0) + (if p.label e.2=k then u e.2 else 0) := by
      unfold fromSide isClass
      change (if _ then 0 else u _) ≤ _
      have := nn e.1;have := nn e.2
      grind
    have v := sumOn_mono p.free (fun k _ => a k)
    rw [sumOn_add] at v
    have b := indicator_le_one nd (p.label e.1) (nn e.1)
    have c := indicator_le_one nd (p.label e.2) (nn e.2)
    rw [gate,ite_eq_right eq]
    change _ ≤ u e.1+u e.2
    grind

theorem total_toll (d : Data vs roots l E L X) (hj : j<3) (p : Marking V)
    (ok : Recognized vs roots r p) :
    (p.free.length:Rat)*toll j ≤ mass p l (edgeFee E L (EU X j) (LU X j)) := by
  have g (a : V) (m : a ∈ p.free) : toll j ≤
      sumOn l (fromSide (isClass p a) E L (EU X j) (LU X j)) := by
    apply class_toll d hj
    · intro t h
      have neq : r ≠ a := fun e => ok.excluded (e ▸ m)
      simp only [isClass,ok.rootLabel t h,decide_eq_false_iff_not,neq,not_false_eq_true]
    · obtain ⟨v,e,h⟩ := ok.used a m
      exact ⟨v,e,decide_eq_true h⟩
  have b := sumOn_mono p.free (f:=fun _ => toll j) (fun i h => g i h)
  rw [sumOn_constant,commute p.free l (fun i => fromSide (isClass p i) E L (EU X j) (LU X j))] at b
  exact Rat.le_trans b (sumOn_mono _ (fun e m => both_ends d hj p ok.distinct e m))

def load (E L : Edge V → Rat) (X : V → Location) (j : Nat) (e : Edge V) :=
  edgeFee E L (EU X j) (LU X j) e / toll j

theorem fractional (d : Data vs roots l E L X) (hj : j<3) :
    Fractional vs roots r l (load E L X j) := by
  have pos := toll_positive hj
  refine ⟨d.loc,?_,?_⟩
  · intro e m
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [load,Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.zero_mul]
    exact Rat.add_nonneg (fee_nn d hj e m _) (fee_nn d hj e m _)
  · intro p ok
    apply Rat.le_of_mul_le_mul_right _ pos
    apply Rat.le_trans (total_toll d hj p ok)
    unfold mass
    rw [←sum_scale]
    apply sumOn_mono
    intro e _
    unfold gate load
    split
    · rw [Rat.zero_mul];exact Rat.le_refl
    · rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)];exact Rat.le_refl

theorem rooted_payment (d : Data vs roots l E L X) (hj : j<3)
    (root : r ∈ roots) (incl : roots ⊆ vs) (nd : vs.Nodup)
    {w : Edge V → Rat} (nn : ∀ e, Within vs e → 0 ≤ w e) :
    sumOn (rootedForest vs roots r w) w * toll j ≤ pay l (edgeFee E L (EU X j) (LU X j)) w := by
  have p := toll_positive hj
  have h := forest_cost (fractional d hj) root incl nd nn
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p))
  unfold pay
  rw [←sum_scale]
  apply sumOn_mono
  intro e _
  have u : load E L X j e * toll j = edgeFee E L (EU X j) (LU X j) e :=
    Rat.div_mul_cancel (Rat.ne_of_gt p)
  rw [Rat.mul_assoc,Rat.mul_comm (w e),← Rat.mul_assoc,u]
  exact Rat.le_refl

end Offline2087.Tax
