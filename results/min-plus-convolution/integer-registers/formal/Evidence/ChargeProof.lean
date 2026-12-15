import Evidence.FastAddress
import Evidence.Fixed
import Evidence.PrimeInverse

namespace Evidence.Band
open RealT4 MinPlus
noncomputable section

/-- One record per actual plan selector can include an ordinary field
inversion. The circuit uses reciprocals of the root and transform lengths.
For the inverse root itself we reserve one additional selector. -/
theorem selectors {p : ℕ} [Fact p.Prime] (s : ℕ) (g : ZMod p)
    (a : ℕ → ZMod p) :
    let n := Fast.events (Fast.plan s g) + 1
    (∀ i, (PrimeInverse.reciprocal (a i)).val = (a i)⁻¹) ∧
    (∑ i ∈ Finset.range n, (PrimeInverse.reciprocal (a i)).cost) ≤
      n*(16*(Fast.slots s p)^5) ∧
    n*(16*(Fast.slots s p)^5) ≤ events g s := by
  intro n
  refine ⟨fun i => PrimeInverse.correct _,?_,?_⟩
  · exact (Finset.sum_le_sum (s:=Finset.range n) (fun i _ =>
      PrimeInverse.quarter s (a i))).trans (by simp [Fast.slots])
  · unfold events
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    unfold n; omega

theorem once {p : ℕ} [Fact p.Prime] (g : ZMod p)
    (x : ℕ → ℤ) (y : ℕ → ZMod p) :
    let s := p-1
    let f := transforms p g
    (Fast.wideRun s g⁻¹ x).val = f.inv x ∧
    (Fast.shortRun s g y).val = f.fwd y ∧
    (Fast.wideRun s g⁻¹ x).ticks ≤ f.fee ∧
    (Fast.shortRun s g y).ticks ≤ f.fee ∧
    events g⁻¹ s ≤ f.fee ∧ events g s ≤ f.fee := by
  obtain ⟨e,h,a,b,_⟩ := metered g x y
  exact ⟨rfl,rfl,a,b,e.trans a,h.trans b⟩

/-- Two groups of D complete passes and the intervening pass are paid
even for slots which produce no requested entry. x, y and z are arbitrary,
so the bound applies also to the adaptive vectors made by pass. -/
theorem passes {p : ℕ} [Fact p.Prime] (g : ZMod p) (D : ℕ)
    (x : ℕ → ℕ → ℤ) (y : ℕ → ℤ) (z : ℕ → ℕ → ZMod p) :
    let s := p-1
    (∑ v ∈ Finset.range D, (Fast.wideRun s g⁻¹ (x v)).ticks)
      + (Fast.wideRun s g⁻¹ y).ticks
      + (∑ v ∈ Finset.range D, (Fast.shortRun s g (z v)).ticks)
      ≤ (D+1+D)*(transforms p g).fee := by
  intro s
  rw [Nat.add_mul (D+1),Nat.succ_mul D]
  refine Nat.add_le_add (Nat.add_le_add ?_ (once g y (z 0)).2.2.1) ?_
  · exact (Finset.sum_le_sum (s:=Finset.range D)
      (fun i _ => (once g (x i) (z i)).2.2.1)).trans (by simp)
  · exact (Finset.sum_le_sum (s:=Finset.range D)
      (fun i _ => (once g (x i) (z i)).2.2.2.1)).trans (by simp)

/-- Raw pass charge dominates all vector executions. -/
theorem pass_funded {p : ℕ} [Fact p.Prime] (g : ZMod p)
    (u D : ℕ) (r : ℕ → ℕ) (X : List AP.Left) (Y : List AP.Right) (ts : List AP.Query)
    (x : ℕ → ℕ → ℤ) (y : ℕ → ℤ) (z : ℕ → ℕ → ZMod p) :
    let s := p-1
    (∑ v ∈ Finset.range D, (Fast.wideRun s g⁻¹ (x v)).ticks)
      + (Fast.wideRun s g⁻¹ y).ticks
      + (∑ v ∈ Finset.range D, (Fast.shortRun s g (z v)).ticks)
      ≤ (pass (transforms p g) u D r X Y ts).cost :=
  (passes g D x y z).trans (Nat.le_add_right _ _)

end
end Evidence.Band
