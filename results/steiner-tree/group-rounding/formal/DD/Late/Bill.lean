import DD.Late.Assign
import DD.Late.Real
import DD.Budget.Region
import DD.Budget.Reserve

/-! A deterministic lower envelope for all late-time savings. The
reserve term is kept in the induction hypothesis on each child, so the
two payments for suppressing child turns cancel exactly once. -/
namespace DD.Late
open Clock Finset KSum Twig Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι)

def bill (i : BTree V) (a : ℝ) (j : BTree V) (b w : ℝ) (m : ℝ) :=
  (A.load i - Price.I m)*near j b + (A.load j - Price.I m)*near i a + Price.I m*w

def rebate (R : ℝ) (i : BTree V) (a : ℝ) (j : BTree V) (b m : ℝ) :=
  A.bank (gain R i a j b) (quota m i j)

def estate (R : ℝ) : BTree V → ℝ → ℝ → ℝ
  | .tip _,w,_ => Price.s*w
  | .fork v i a j b,w,L =>
    let t := BTree.fork v i a j b
    let m := A.rate t
    estate R i a (near j b) + estate R j b (near i a) +
      (bill A i a j b w m - slope m * cap t w L - rebate A R i a j b m)

variable {A} {i j t : BTree V} {a b w L R : ℝ} {v : V}

theorem identity (U : Finset V) (v : V) (i j : BTree V) (a b x y w α β : ℝ) :
    plain (wet U i) (wet U j) x y w =
      (unmarked (labels i) U-unmarked (labels (.fork v i a j b)) U)*y +
      (unmarked (labels j) U-unmarked (labels (.fork v i a j b)) U)*x +
      unmarked (labels (.fork v i a j b)) U*w ∧
    payout (wet U i) (wet U j) α β =
      (unmarked (labels i) U-unmarked (labels (.fork v i a j b)) U)*α +
      (unmarked (labels j) U-unmarked (labels (.fork v i a j b)) U)*β := by
  by_cases h : labels i ⊆ U <;> by_cases k : labels j ⊆ U <;>
    simp [plain,payout,unmarked,labels_fork,wet,union_subset_iff,h,k]

theorem baseline (m : A.Region (.fork v i a j b)) (w : ℝ) :
    A.last (fun U => plain (wet U i) (wet U j) (near i a) (near j b) w) =
    bill A i a j b w (A.rate (.fork v i a j b)) := by
  simp_rw [fun S => (identity S v i j a b (near i a) (near j b) w 0 0).1]
  simp only [Lin.add,Lin.times,Lin.sub,m.left.locked,m.right.locked,m.locked];rfl

theorem potential_exact (m : A.Region (.fork v i a j b)) (T y w L : ℝ) :
    (A.load i - A.load (.fork v i a j b)) * potential i j T y w L =
    (Price.s - A.load (.fork v i a j b)) * potential i j T y w L := by
  cases i with
  | tip v => rw [m.left.leaf]
  | fork => simp [potential,inner]

theorem potential_other (m : A.Region (.fork v i a j b)) (T y w L : ℝ) :
    (A.load j - A.load (.fork v i a j b)) * potential j i T y w L =
    (Price.s - A.load (.fork v i a j b)) * potential j i T y w L := by
  cases j with
  | tip u => rw [m.right.leaf]
  | fork => simp [potential,inner]

theorem turns (m : A.Region (.fork v i a j b)) (w L : ℝ) :
    let H := min (near i a) (near j b)
    A.last (fun U => payout (wet U i) (wet U j)
      (potential i j H (near j b) w L) (potential j i H (near i a) w L)) =
    (Price.s - A.load (.fork v i a j b)) * cap (.fork v i a j b) w L := by
  intro H
  simp_rw [fun S => (identity S v i j a b 0 0 0 (potential i j H (near j b) w L)
    (potential j i H (near i a) w L)).2]
  simp only [Lin.add,Lin.times,Lin.sub,m.left.locked,m.right.locked,m.locked]
  rw [potential_exact m,potential_other m,←mul_add];rfl

theorem saving (m : A.Region (.fork v i a j b)) (R : ℝ) :
    A.Saving (gain R i a j b) (max (near i a) (near j b)) := by
  exact ⟨ite_eq_left rfl, fun U _ => gain_nn m.left.legal m.legal.2.1 m.right.legal
    m.legal.2.2.2 U⟩

theorem budget (m : A.Region (.fork v i a j b)) (R w L : ℝ) :
    let t := BTree.fork v i a j b
    A.last (charge R i a j b w L) ≤
      bill A i a j b w (A.rate t) - slope (A.rate t)*cap t w L -
      rebate A R i a j b (A.rate t) +
      Price.reserve*(cap i a (near j b)+cap j b (near i a)) - Price.reserve*cap t w L := by
  intro t
  let α := cap t w L
  let l := cap i a (near j b)
  let r := cap j b (near i a)
  let z := quota (A.rate t) i j
  have T := cap_nn m.legal w L
  have hn := add_nonneg (cap_nn m.left.legal a (near j b)) (cap_nn m.right.legal b (near i a))
  obtain ⟨p,c⟩ := quota_bounds m.positive i j
  have cost := (saving m R).due p
    (add_nonneg (add_nonneg T (cap_nn m.left.legal a (near j b)))
      (cap_nn m.right.legal b (near i a)))
  have fees := own_quote (m.substantial trivial).le v a b w L T
  have upper := mul_le_mul_of_nonneg_right c hn
  unfold charge
  simp only [costAt,Lin.sub]
  rw [baseline m,turns m]
  change bill A i a j b w (A.rate t) - (Price.s-Price.I (A.rate t))*α -
      A.last (fun U => max 0 (gain R i a j b U-(α+l+r))) ≤ _
  change rebate A R i a j b (A.rate t) - z*(α+l+r) ≤ _ at cost
  change (Price.s-Price.I (A.rate t))*α-z*α ≥ (slope (A.rate t)+Price.reserve)*α at fees
  change z*(l+r) ≤ Price.reserve*(l+r) at upper
  change _ ≤ _ - _ * α - _ + Price.reserve*(l+r) - Price.reserve*α
  linarith only [cost,fees,upper]

end
end DD.Late
