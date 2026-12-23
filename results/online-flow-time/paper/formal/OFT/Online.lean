module

public import OFT.Sample

/-! Mean queue during the train and the resulting integrated bound.
In all time models the start is rounded up before drawing the sizes. -/
@[expose] public section

noncomputable section
namespace OFT.Draw
open Finset

variable {g : Gaps} (P : Draw g) {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [LinearOrder κ] {σ : ι → ℝ} {s : Stream κ}
  {A : (ι → P.α) → Run (ι ⊕ κ)} {H ξ U : ℝ}

theorem avg_queue (hr : P.Residual H ξ) (hg : Positive g)
    (hs : ∀ i, 1 ≤ σ i) (hu : ∀ i, σ i*H ≤ U)
    (hU : 0 < U) (hξ : ξ ≤ g.sum) (hq : ∀ j, s.q j ≤ U) (hT : s.T = P.start σ)
    (ha : ∀ ω, Feasible (s.r ι) (s.p (P.old σ ω)) (A ω))
    (hb : ∀ ω ν t, BlindUntil (A ω) (A ν) t)
    {t : ℝ} (ht : s.T ≤ t) (he : t ≤ s.T+s.dur) :
    ((Fintype.card ι : ℝ)*P.π*(g.sum-ξ)-1)/U ≤
      (P.law.iid ι).E (fun ω => (A ω).queue (s.r ι) t) := by
  let D := P.law.iid ι
  have hp (i : ι) := lt_of_lt_of_le zero_lt_one (hs i)
  have hold := sum_le_sum (s:=univ) fun i _ => P.residual_i hr hp ha hb hg i (hu i) t
  rw [sum_add_distrib,← mul_sum,←sum_mul,←sum_mul] at hold
  have hcap := D.mono fun ω => s.backlog (ha ω) ht he hU.le hq
  rw [Law.sub,Law.const,P.avg_old,Law.add,Law.scale,Law.sumE] at hcap
  have hsig : (Fintype.card ι : ℝ) ≤ ∑ i, σ i := by
    simpa using sum_le_sum (s:=univ) (fun i _ => hs i)
  have hc : (Fintype.card ι:ℝ)*P.π*(g.sum-ξ) ≤ (∑ i, σ i)*P.π*(g.sum-ξ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsig P.atom.le) (sub_nonneg.mpr hξ)
  have ht' := hT.le.trans (P.start_ub hg hp)
  rw [div_le_iff₀ hU]
  simp only [fun ω => s.jobs (A ω) ht,Law.add,Law.sumE] at *
  unfold D at *
  linarith

theorem avg_online (hr : P.Residual H ξ) (hg : Positive g)
    (hs : ∀ i, 1 ≤ σ i) (hu : ∀ i, σ i*H ≤ U)
    (hU : 0 < U) (hξ : ξ ≤ g.sum) (hq : ∀ j, s.q j ≤ U) (hT : s.T = P.start σ)
    (ha : ∀ ω, Feasible (s.r ι) (s.p (P.old σ ω)) (A ω))
    (hb : ∀ ω ν t, BlindUntil (A ω) (A ν) t) :
    s.dur * (((Fintype.card ι : ℝ)*P.π*(g.sum-ξ)-1)/U) ≤
      (P.law.iid ι).E (fun ω => (A ω).flow (s.r ι)) := by
  have h := (P.law.iid ι).average_area ha
    (show s.T ≤ s.T+s.dur from le_add_of_nonneg_right s.dn)
    (fun _ ht he => P.avg_queue hr hg hs hu hU hξ hq hT ha hb ht he.le)
  rwa [add_sub_cancel_left] at h

end OFT.Draw
