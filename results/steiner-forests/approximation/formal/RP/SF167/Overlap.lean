import RP.SF167.Pooling
namespace R67.Bid
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq E]
  {g : Net V E D} {P : Finset E} (x : I → Bid E D)

def fraction (a : I → ℚ) (j : Mask D) : ℚ :=
  ∑ i, if j ∈ (x i).claim then a i else 0

def debitTo (v : Mask D → ℚ) (i : I) : ℚ :=
  ∑ σ ∈ (x i).claim, v σ

omit [DecidableEq I] [DecidableEq E] in
theorem ledger_sum (a : I → ℚ) (v : Mask D → ℚ) :
    (∑ i, a i*debitTo x v i) = ∑ σ, v σ*fraction x a σ := by
  unfold debitTo fraction
  simp only [mul_sum]
  rw [sum_comm (s:=(univ : Finset (Mask D)))]
  apply sum_congr rfl
  intro i _
  simp only [mul_ite,mul_zero,←sum_filter,mul_comm]
  simp

omit [DecidableEq I] [DecidableEq E] in
theorem fraction_nn {a : I → ℚ} (ha : ∀ i, 0 ≤ a i) (σ : Mask D) :
    0 ≤ fraction x a σ := by
  apply sum_nonneg
  intro i _
  split
  · exact ha _
  · exact le_rfl

omit [Fintype I] [DecidableEq E] in
theorem collision_nn {v : Mask D → ℚ} (hv : ∀ σ, 0 ≤ v σ) (i j : I) :
    0 ≤ collision x v i j := by
  unfold collision
  split
  · exact le_rfl
  apply sum_nonneg
  intro σ _
  split
  · exact hv _
  · exact le_rfl

omit [DecidableEq E] in
theorem inbound {Z : R → Stamp V} {A : Finset R} (book : g.Funded P Z A)
    {a : I → ℚ} (ha : ∀ i, 0 ≤ a i) (hc : ∀ σ, fraction x a σ ≤ massCap)
    (j : I) (hj : certified g P (x j)) :
    ∑ i, a i * collision x (g.exposure Z A) i j ≤ massCap * g.bill (x j).buy := by
  let v := fun σ => if (x j).seen σ then g.exposure Z A σ else 0
  have hp : ∀ σ, 0 ≤ v σ := by
    intro σ
    unfold v
    split
    · exact sum_nonneg (fun _ _ => (Stamp.pos _).le)
    · exact le_rfl
  have h1 : ∀ i, collision x (g.exposure Z A) i j ≤ debitTo x v i := by
    intro i
    unfold collision
    split
    · exact sum_nonneg (fun i _ => hp i)
    · exact le_rfl
  have ht : ∑ σ, v σ ≤ g.bill (x j).buy := by
    unfold v
    rw [←sum_filter]
    exact seen_cost book hj _ (fun _ h => (mem_filter.mp h).2)
  apply le_trans (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h1 i) (ha i))
  rw [ledger_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht cap_pos.le)
  rw [mul_sum]
  exact sum_le_sum fun σ _ =>
    (mul_le_mul_of_nonneg_left (hc σ) (hp σ)).trans_eq (mul_comm _ _)

omit [DecidableEq E] in
theorem total_overlaps {Z : R → Stamp V} {A : Finset R} (book : g.Funded P Z A)
    {a : I → ℚ} (ha : ∀ i, 0 ≤ a i) (hc : ∀ σ, fraction x a σ ≤ massCap)
    (hx : ∀ i, certified g P (x i)) :
    (∑ i, ∑ j, a i * a j * collision x (g.exposure Z A) i j) ≤
       massCap * ∑ i, a i * g.bill (x i).buy := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm massCap]
  apply le_trans _ (mul_le_mul_of_nonneg_left (inbound x book ha hc j (hx j)) (ha j))
  rw [mul_sum]
  exact sum_le_sum (fun _ _ => by ring_nf; exact le_rfl)

omit [DecidableEq E] in
omit [Fintype I] in
theorem scaled_collision (y : Mask D → ℚ) (i j : I) :
    collision x (fun σ => refundCap * y σ) i j = refundCap * collision x y i j := by
  unfold collision
  split
  · simp
  rw [mul_sum]
  simp only [mul_ite,mul_zero]

omit [DecidableEq E] in
theorem all_scaled {Z : R → Stamp V} {A : Finset R} (book : g.Funded P Z A)
    {a : I → ℚ} (ha : ∀ i, 0 ≤ a i) (hc : ∀ σ, fraction x a σ ≤ massCap)
    (hx : ∀ i, certified g P (x i)) :
    (∑ i, ∑ j, a i * a j * collision x (fun σ => refundCap * g.exposure Z A σ) i j) ≤
       refundCap * massCap * ∑ i, a i * g.bill (x i).buy := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (total_overlaps x book ha hc hx) ref_pos.le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [scaled_collision, mul_left_comm]

variable [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype I] in
theorem pool_drift {F : Finset E} {h : History E} (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F)
    (hx : ∀ i, certified g P (x i)) (hn : ∀ i, (0:Mask D) ∉ (x i).claim)
    (A : Finset I) :
    let w := g.credit P F h
    let y := g.exposure (g.records h P 0).get univ
    let Q := (pool x A).buy
    g.bill Q + r*g.opt (P ∪ Q) - r*g.bill F ≤
      (∑ i ∈ A, (g.bill (x i).buy-r*debitTo x w i)) +
      r*(∑ i ∈ A, ∑ j ∈ A, collision x y i j) := by
  intro w y Q
  have ok := secured x A (fun i _ => hx i)
  obtain ⟨H,_,hc,hpaid⟩ := actual_refund ok hf hh
  rw [safe_total x A (fun i _ => hx i) (fun i _ => hn i)] at hpaid
  have hv : ∑ i ∈ A, debitTo x w i ≤ (∑ i ∈ A, ∑ j ∈ safe x A i, w j) +
      ∑ i ∈ A, ∑ j ∈ A, collision x y i j := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => cancellation x A (g.refunds _ _ _ hf hh).1 i
  have hq : g.opt (P ∪ Q) ≤ g.bill H := g.opt_le hc
  have hu : g.bill Q ≤ ∑ i ∈ A, g.bill (x i).buy := pool_bound x A g
  rw [sum_sub_distrib,←mul_sum]
  change g.bill H + ∑ i ∈ A, ∑ j ∈ safe x A i, w j ≤ g.bill F at hpaid
  linarith only [hu,mul_le_mul_of_nonneg_left hv r_pos.le,
    mul_le_mul_of_nonneg_left hq r_pos.le,mul_le_mul_of_nonneg_left hpaid r_pos.le]

end
end R67.Bid
