import RP.SF165.Ledger.Service
import RP.SF165.Ledger.Apportion

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

variable [Fintype E] [QCode V] [QCode E] [QCode D]
  {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
  {A : Rate.Atlas} {hp : (g.labels P h).Nonempty}

open R67.Era.Season.Scene.Brief (realUse theta_range calm_time same_lifetime)
variable (M : Round a Z b key L s₀ τ z)

def scalePay (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (J : Finset V) :=
  adj a z J + Pricing.fraction g P h (finalMask g P F T J)*(stage a z J).c

omit tune [Fintype E] [QCode D] [QCode V] [QCode E]
    [DecidableEq D] in
theorem kind_pr (i : Mask D) :
    (kind g P h s₀ i).pr = Pricing.priority g P h i := by
  unfold kind Rate.classify
  split_ifs <;> simp_all [Rate.Kind.pr]

omit [Fintype E] [QCode D] [QCode V] [QCode E] [DecidableEq D] in
theorem adjust_on (hp : Pricing.priority g P h (finalMask g P F T J)=true) :
    adj a z J=(stage a z J).c := by simp [adj,Brief.θ,hp]

omit [Fintype E] [QCode D] [QCode V] [QCode E] [DecidableEq D] in
theorem adjust_off (hp : ¬Rebate.Hold g P F h T J) :
    adj a z J=0 ∧ scalePay a z J=0 := by
  simp [adj,scalePay,stage,hp,offPlan,Rate.idle]

omit [Fintype E] [QCode D] [QCode V] [QCode E] [DecidableEq D] in
theorem credit_time (hJ : Rebate.Hold g P F h T J) :
    scalePay a z J*g.publicTime P h (finalMask g P F T J)=adj a z J*(2*age g P F T J) := by
  let H := finalMask g P F T J
  have hl := last_posted a.clock (Rebate.last a.clock hJ)
  by_cases hp : Pricing.priority g P h H=true
  · have hx := Pricing.exposure_time hl hp
    rw [same_lifetime a (classical_hold hJ)] at hx
    rw [scalePay,adjust_on hp]
    linarith only [congrArg (fun t => (stage a z J).c*t) hx]
  obtain ⟨hy,he⟩ := calm_time a (classical_hold hJ) (Bool.eq_false_iff.mpr hp)
  have hd : 0 < 2*age g P F T J-g.publicTime P h H := by unfold H;linarith only [hy,he]
  have hf := (Pricing.exposure_fraction a.history hl).2.2 (Bool.eq_false_iff.mpr hp)
  rw [scalePay,hf,adj,Brief.θ]
  unfold H at hp
  rw [ite_eq_right hp]
  unfold H at hd
  field_simp
  ring

namespace Round
include M

theorem paid_head (hJ : Rebate.Hold g P F h T J) :
    let i := finalMask g P F T J
    Rate.Paid (kind g P h s₀ i) (s₀ i) (Pricing.fraction g P h i) (missing L i) (z i) :=
  M.terms.money _ (last_posted a.clock (Rebate.last a.clock hJ))

theorem permit (hJ : Rebate.Hold g P F h T J) :
    let i := finalMask g P F T J
    Rate.Permits ((z i).toSignal.role (kind g P h s₀ i) (realUse a i)) (stage a z J) := by
  intro i
  simp only [stage,ite_eq_left hJ]
  exact (M.paid_head hJ).plans (realUse a i)

theorem bounds (J : Finset V) : Limits (stage a z J) := by
  by_cases hJ : Rebate.Hold g P F h T J
  · exact limits (M.permit hJ)
  simpa only [stage,ite_eq_right hJ] using (show Limits offPlan from off_limits)

theorem ordinary (hJ : Rebate.Hold g P F h T J)
    (hf : Pricing.priority g P h (finalMask g P F T J) = false) :
    Rate.Permits .ordinary (stage a z J) := by
  have hh := M.permit hJ
  simp only [Rate.Signal.role,kind_pr,hf,Bool.false_eq_true,ite_false] at hh
  exact hh

theorem adjustment (J : Finset V) :
    -Cfg.a ≤ 2*adj a z J ∧ adj a z J ≤ (stage a z J).c ∧ (stage a z J).c ≤ Cfg.K := by
  have ht := M.bounds J
  refine ⟨?_,?_,ht.upper⟩
  · by_cases hh : Rebate.Hold g P F h T J
    · by_cases hf : Pricing.priority g P h (finalMask g P F T J)=true
      · rw [adjust_on hf]
        exact ht.lower
      have hx := (M.ordinary hh (Bool.eq_false_iff.mpr hf)).ordinary.2
      exact (show -Cfg.a ≤ 0 by decide +kernel).trans (mul_nonneg (by norm_num)
        (mul_nonneg hx (theta_range a (classical_hold hh)).1.le))
    rw [(adjust_off hh).1,mul_zero]
    decide +kernel
  · by_cases hh : Rebate.Hold g P F h T J
    · by_cases hf : Pricing.priority g P h (finalMask g P F T J)=true
      · exact (adjust_on hf).le
      exact mul_le_of_le_one_right (M.ordinary hh (Bool.eq_false_iff.mpr hf)).ordinary.2
        (theta_range a (classical_hold hh)).2
    simp only [(adjust_off hh).1,stage,ite_eq_right hh]
    exact le_rfl

end Round
end
end R65.Ledger
