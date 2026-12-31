import RP.SF165.Rate.Economy

namespace R65.Rate
open Cfg

def Plan.plain (P : Plan) :=
  P.z = 0 ∧ P.ell = 0 ∧ P.rho = 0 ∧ P.far = 0 ∧ P.L = 0 ∧ P.J = 0 ∧
    P.lam = 0 ∧ P.g1 = 0 ∧ P.g2 = 0

theorem Permits.plain {t : Role} {P : Plan} (hp : Permits t P) (h : t ≠ .upgrade) :
    P.plain := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu⟩ := hp.shape
  exact hu h

theorem Permits.ordinary {P : Plan} (hp : Permits .ordinary P) : P.y = 0 ∧ 0 ≤ P.c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu,_⟩ := hp.shape
  exact hu rfl

variable {k : Kind} {s f : ℚ} {miss : Bool} {z : Action}

theorem Paid.upgrade_only (h : Paid k s f miss z) (real : Bool)
    (hu : ¬(z.plan real).plain) :
    k = .priority ∧ miss = false ∧ z.send = true ∧ z.sendB = true ∧ real = true := by
  have ht : z.toSignal.role k real = .upgrade := by
    by_contra ne
    exact hu ((h.plans real).plain ne)
  have he := h.authorize.2.2.2.2.2.2.1
  unfold Signal.role at ht
  split at ht
  next =>
    split at ht
    next hk =>
      simp only [Bool.and_eq_true,beq_iff_eq] at hk
      have hs := he.symm.trans hk.1.2
      simp only [Bool.and_eq_true] at hs
      have hmiss : miss = false := by
        cases miss
        · rfl
        exact (Bool.false_ne_true hs.1).elim
      exact ⟨hk.1.1,hmiss,hk.1.2,hs.2,hk.2⟩
    contradiction
  contradiction

theorem Paid.ordinary_role (h : Paid k s f miss z) (hk : k.pr = false) (real : Bool) :
    (z.plan real).plain ∧ (z.plan real).y = 0 ∧ 0 ≤ (z.plan real).c := by
  have hp := h.plans real
  simp only [Signal.role,hk,Bool.false_eq_true,ite_false] at hp
  exact ⟨hp.plain (by decide),hp.ordinary⟩

theorem Paid.lists (h : Paid k s f miss z) :
    0 ≤ z.allow/Q ∧ z.allow/Q ≤ z.hazard/Q ∧ z.hazard/Q ≤ 1 ∧
    (miss = true → z.allow/Q = 0 ∧ z.send = false) := by
  have hQ : 0 < Q := by decide +kernel
  obtain ⟨ha,hb,hc,_,_,_,hd,he⟩ := h.authorize
  refine ⟨div_nonneg ha hQ.le,div_le_div_of_nonneg_right hb hQ.le,(div_le_one hQ).mpr hc,?_⟩
  intro hm
  rw [he hm,hd,hm]
  exact ⟨zero_div _,rfl⟩

end R65.Rate
