import RP.SF165.Ledger.Limits

/-! Pointwise consequences of the same A1/A2 price cell. The inequalities
use actual occurrence credit, never the average of a different role. -/
namespace R65.Rate.LocalCharge
noncomputable section
open R65.Ledger
variable {P : Plan} {s u x : ℚ} {b : Bool} {one : Prop}

structure Basic (P : Plan) (s : ℚ) (b : Bool) (one : Prop) (u x : ℚ) : Prop where
  gain : P.rho ≤ u
  single : one → A1 s b P-P.rho+u ≤ x
  other : ¬one → A2 b P-P.rho+u ≤ x

theorem half_max (h : Ledger.Limits P) : P.half ≤ 1 := by
  unfold Plan.half
  linarith only [h.upper,show Cfg.a+Cfg.K ≤ 2 by decide +kernel]

theorem third (P : Plan) : 3*target P=2*P.half := by
  unfold target Plan.half
  ring

theorem first_part (s : ℚ) (b : Bool) (P : Plan) :
    P.half/2 ≤ A1 s b P ∧
    target P-P.ell/6-s*P.z*(2-Cfg.portion)/4+P.rho ≤ A1 s b P ∧
    target P-P.g1-P.ell/6-s*P.z/4+P.rho ≤ A1 s b P ∧
    target P+2*P.g2-P.ell/6-P.z+P.rho ≤ A1 s b P := by
  have hm : max (max (P.half/2) (target P-P.ell/6-s*P.z*(2-Cfg.portion)/4+P.rho))
      (max (target P-P.g1-P.ell/6-s*P.z/4+P.rho)
        (target P+2*P.g2-P.ell/6-P.z+P.rho)) ≤ A1 s b P := by
    cases b
    · exact le_max_left _ _
    exact le_rfl
  exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hm),
    (le_max_right _ _).trans ((le_max_left _ _).trans hm),
    (le_max_left _ _).trans ((le_max_right _ _).trans hm),
    (le_max_right _ _).trans ((le_max_right _ _).trans hm)⟩

theorem second_part (b : Bool) (P : Plan) :
    target P-P.g1 ≤ A2 b P ∧ target P+2*P.g2 ≤ A2 b P := by
  have hm : max (target P-P.g1) (target P+2*P.g2) ≤ A2 b P := by
    cases b
    · exact le_max_left _ _
    exact le_rfl
  exact ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hm⟩

theorem open_part (s : ℚ) (P : Plan) :
    target P+2*P.g1-P.z/2+P.rho ≤ A1 s false P ∧
    target P-P.g2-P.z/2+P.rho ≤ A1 s false P ∧
    target P+2*P.g1 ≤ A2 false P :=
  ⟨(le_max_left _ _).trans (le_max_right _ _),
   (le_max_right _ _).trans (le_max_right _ _),le_max_right _ _⟩

namespace Basic
variable (h : Basic P s b one u x)
include h

theorem floor {t : Role} (hp : Permits t P) (hs : 0 ≤ s) : P.half/2 ≤ x := by
  have ha := hp.A_order hs b
  by_cases he : one
  · linarith only [h.single he,h.gain,ha.1]
  linarith only [h.other he,h.gain,ha.1,ha.2.1]

theorem strong (hp : Ledger.Limits P)
    (hu : one → P.ell/6+s*P.z*(2-Cfg.portion)/4 ≤ u) : target P ≤ x := by
  by_cases he : one
  · linarith only [h.single he,hu he,(first_part s b P).2.1]
  linarith only [h.other he,h.gain,(second_part b P).2,hp.g2]

theorem joint (hu : one → P.ell/6+s*P.z/4 ≤ u) : target P-P.g1 ≤ x := by
  by_cases he : one
  · linarith only [h.single he,hu he,(first_part s b P).2.2.1]
  linarith only [h.other he,h.gain,(second_part b P).1]

theorem bridge (hu : one → P.ell/6+P.z ≤ u) : target P+2*P.g2 ≤ x := by
  by_cases he : one
  · linarith only [h.single he,hu he,(first_part s b P).2.2.2]
  linarith only [h.other he,h.gain,(second_part b P).2]

theorem lone_wall (hb : b=false) (hu : one → P.z/2 ≤ u) : target P+2*P.g1 ≤ x := by
  subst b
  by_cases he : one
  · linarith only [h.single he,hu he,(open_part s P).1]
  linarith only [h.other he,h.gain,(open_part s P).2.2]

theorem two_walls (hp : Ledger.Limits P) (hb : b=false)
    (hu : one → P.z/2 ≤ u) : target P-P.g2 ≤ x := by
  subst b
  by_cases he : one
  · linarith only [h.single he,hu he,(open_part s P).2.1]
  linarith only [h.other he,h.gain,(second_part false P).2,hp.g2]
end Basic

end
end R65.Rate.LocalCharge
