import Word3.LinkProbeUse

/-! Avoid reducing the first event list or its length to prove the identity
of the current score and the initial score. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1700
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W U κ k : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

private theorem first_score {A E : Type} [DecidableEq A] {d h l ell : ℕ}
    (X : Rank.Data A p d) (S : Rank.Returns E p d ell) (k : ℕ) :
    let Q := X.finish k h l S 0
    (X.tailChecks Q.1 Q.2 k).second.before = S.total := rfl

variable (b : Orbit.Fixed p (25*m)) (J : Job p rankOrder)

theorem first_value (j : ℕ) : value b J 0 j false = (report0 b J).total :=
  first_score (h:=highRows p m J.blocks) (l:=lowRows p m J.blocks) J.D (report0 b J) rankOrder

theorem first_state :
    (trace b J 0).1 = J.D.middle rankOrder (highRows p m J.blocks) (lowRows p m J.blocks) :=
  congrArg Prod.fst (Rank.Data.finish.eq_1 J.D rankOrder (highRows p m J.blocks)
    (lowRows p m J.blocks) (report0 b J))

end Word3.Probe.Link.Launch

