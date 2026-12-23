module

public import OFT.Estimate

/-! The two information regimes of Theorem 4. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u

variable {m : ℕ} {μ : ℝ} {slot : Bool}

theorem estimate_admissible (slot : Bool) (m : ℕ) (μ : ℝ) :
    Admissible (steps slot true m μ) (estimatePolicy slot) := by
  constructor
  · intro ι ft I hi;exact (estimate_legal hi).attempt
  · intro ι κ ft ft' I J hi hj t h
    have a := named_exec (I.mask slot) I.name 2
    have b := named_exec (J.mask slot) J.name 2
    exact uniform (dispatch 2).sound a b (named_stack_stable _ _ _) (named_stack_stable _ _ _)
      (mask_boards hi hj (estimate_legal hi).1 (estimate_legal hj).1 h)

theorem estimate_upper (slot : Bool) (m : ℕ) (hμ : 1 ≤ μ) :
    (estimatePolicy slot).worst (steps slot true m μ) ≤
      ENNReal.ofReal (24*(1+min (m:ℝ) μ)) := by
  have hn : 0 ≤ min (m:ℝ) μ := le_min (Nat.cast_nonneg _) (by linarith)
  refine worst_le (by positivity) ?_
  intro ι ft I hi
  refine ⟨(estimate_legal hi).1,?_⟩
  rw [opt_eq I.toInstance]
  have hb : Feasible (I.mask slot).r (I.mask slot).p (srpt I.toInstance) := by
    rw [Input.mask_p hi];exact srpt_feasible I.toInstance
  exact named_bound (I.mask slot) I.name hn (Input.mask_bound hi hμ) hb

/-- Without a certified estimate, see T4_no_estimate. With one, the
ratio is controlled simultaneously by m and μ. -/
theorem T4 (hm : 1 ≤ m) (hμ : 1 ≤ μ) (slot : Bool) :
    let K := steps slot true m μ
    let s := min (m:ℝ) μ
    ENNReal.ofReal s ≤ randCR.{u} K ∧ randCR.{u} K ≤ detCR K ∧
    detCR K ≤ ENNReal.ofReal (24*(1+s)) ∧
    Admissible K (estimatePolicy slot) ∧ (estimatePolicy slot).Serial K ∧
    (estimatePolicy slot).worst K ≤ ENNReal.ofReal (24*(1+s)) := by
  have h := estimate_admissible slot m μ
  have he := estimate_upper slot m hμ
  exact ⟨estimate_lower hm hμ slot,rand_le_det _,(det_le h).trans he,h,
    fun I _ => (named_exec (I.mask slot) I.name 2).serial (named_stack_stable _ _ _),he⟩

/-- An ordinary two-sided prediction supplies a usable lower estimate
only if the overestimate factor is available. -/
theorem two_sided {p q α γ : ℝ} (hp : 0 < p) (ha : 0 < α) (hg : 0 < γ)
    (hl : p ≤ α*q) (hh : q ≤ γ*p) :
    0 < q/γ ∧ q/γ ≤ p ∧ p ≤ (α*γ)*(q/γ) := by
  have hq : 0 < q := pos_of_mul_pos_right (hp.trans_le hl) ha.le
  refine ⟨div_pos hq hg,(div_le_iff₀ hg).mpr (by rwa [mul_comm]),?_⟩
  rw [mul_assoc,mul_div_cancel₀ _ hg.ne']
  exact hl

end OFT
