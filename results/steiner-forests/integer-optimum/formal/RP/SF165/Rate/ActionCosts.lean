import RP.SF165.Rate.Payment
import RP.SF165.Rate.PlanConvex

namespace R65.Rate
open Cfg

theorem share_eq (s q : ℚ) (A : Body) :
    share s q A = (1-q)*S s A + q*H s A := by
  unfold share S H C
  ring

variable {k : Kind} {s f : ℚ} {miss : Bool} {z : Action}
namespace Paid
variable (hz : Paid k s f miss z)
include hz

theorem authorize :
    0 ≤ z.allow ∧ z.allow ≤ z.hazard ∧ z.hazard ≤ Q ∧
    0 ≤ bit z.sendB ∧ bit z.sendB ≤ bit z.notify ∧ bit z.notify ≤ 1 ∧
    z.send = (!miss && z.sendB) ∧ (miss = true → z.allow = 0) := by
  obtain ⟨j,he⟩ := hz.signal_ok
  have h := signal_bounds miss j
  rw [← he] at h
  exact h

theorem silent (hf : z.send = false) : z.allow = 0 := by
  obtain ⟨j,he⟩ := hz.signal_ok
  have ht : ∀ b : Bool, ∀ u : Index, (signal b u).send = false → (signal b u).allow = 0 := by
    decide +kernel
  change z.toSignal.allow = 0
  rw [he]
  exact ht miss j ((congrArg Signal.send he).symm.trans hf)

theorem has_pure {c : Bill} (hc : c ∈ billsPure k miss z.toSignal) :
    -σ ≤ margin k z.toSignal (contract k s f) z.toBody c :=
  hz.money _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hc))))

theorem receive (hm : miss = false) (real : Bool) : (z.plan real).D ≤ r*z.v+σ := by
  have h (j) (h' : Bill.receive j ∈ billsPure k miss z.toSignal) :
      (z.plan j).D ≤ r*z.v + σ := by
    have hl := hz.has_pure h'
    change -σ ≤ r*z.v-(z.plan j).D at hl
    linarith only [hl]
  cases real
  · cases hk : k.pr
    · rw [hz.same hk]
      exact h true (by simp [billsPure,hm])
    exact h false (by simp [billsPure,hm,hk])
  exact h true (by simp [billsPure,hm])

theorem tap (hm : miss = false) (hn : z.notify = true) :
    (z.plan true).c+doc+ex ≤ r*z.v+(z.plan true).x+σ := by
  have hl := hz.has_pure (c:=.notify) (by simp [billsPure,hm,hn])
  change -σ ≤ r*z.v+(z.plan true).x-(z.plan true).c-doc-ex at hl
  linarith only [hl]

theorem last_one (hm : miss = false) :
    a-f*(z.plan true).c+(s-1)*(z.plan true).x ≤ S s z.toBody+σ := by
  have hl := hz.has_pure (c:=.lastOne) (by simp [billsPure,hm])
  change -σ ≤ S s z.toBody-a+f*(z.plan true).c-(s-1)*(z.plan true).x at hl
  linarith only [hl]

theorem last_two (hm : miss = false) (real : Bool) :
    a-f*(z.plan real).c+(s-2)*(z.plan real).x-(z.plan real).y ≤ H s z.toBody+σ := by
  have h (j) (h' : Bill.lastTwo j ∈ billsPure k miss z.toSignal) :
      a-f*(z.plan j).c+(s-2)*(z.plan j).x-(z.plan j).y ≤ H s z.toBody+σ := by
    have hl := hz.has_pure h'
    change -σ ≤ H s z.toBody-a+f*(z.plan j).c-(s-2)*(z.plan j).x+(z.plan j).y at hl
    linarith only [hl]
  cases real
  · cases hk : k.pr
    · rw [hz.same hk]
      exact h true (by simp [billsPure,hm])
    exact h false (by simp [billsPure,hm,hk])
  exact h true (by simp [billsPure,hm])

omit hz in
theorem due_of {x y : ℚ} (h : -σ ≤ x-y) : y ≤ x+σ := by linarith only [h]

theorem normal (hm : miss = false) (db : Bool) :
    normMax s f (normalJ db) ≤ (if db then H s z.toBody else S s z.toBody) + σ := by
  have hl := hz.has_pure (c:=.normal db) (by cases db <;> simp [billsPure,hm])
  exact due_of hl

theorem basic_pure (hm : miss = false) (db : Bool) :
    2*a/3+(s-normalJ db)*d ≤ (if db then H s z.toBody else S s z.toBody) + σ :=
  (le_max_left _ _).trans (hz.normal hm db)

theorem ordinary_pure (hm : miss = false) (db : Bool)
    {P : Plan} (hp : Permits .ordinary P) :
    ordCost s f (normalJ db) P ≤ (if db then H s z.toBody else S s z.toBody) + σ := by
  induction hp with
  | atom h =>
    exact ((le_upper h (ordCost s f (normalJ db))).trans (le_max_right _ _)).trans (hz.normal hm db)
  | @combine m P hu _ ih =>
    have h := m.avg_le hu ih
    simpa only [ordCost,Plan.avg,W3.avg_add,W3.avg_mul,W3.avg_div,W3.avg_const hu] using h

theorem at_cut (hm : miss = false) (j : Cut) :
    pureMax k s f s (z.toSignal.eligible k) j ≤ share s (j.atF f) z.toBody + σ := by
  have hj : j ∈ cuts := by cases j <;> decide
  have hb : Bill.critical j ∈ billsPure k miss z.toSignal := by
    simp only [billsPure,hm,Bool.false_eq_true,ite_false]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,hj,rfl⟩))
  exact due_of (hz.has_pure hb)

theorem priority_pure (hm : miss = false) {role : Role} {P : Plan}
    (hp : Permits role P) (hr : role ≠ .ordinary) {q : ℚ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    pureCost k s f s q (decide (q=1)) (z.toSignal.eligible k) P ≤
      (1-q)*S s z.toBody + q*H s z.toBody + σ := by
  rw [← share_eq]
  have hf := hz.valid.2.2.1
  have hf' := hz.valid.2.2.2.1
  apply priority_cost_bound hp hr hf hq
  intro p h
  apply all_cuts hf hf' hq hq'
  intro j
  exact (le_upper h (pureCost k s f s (j.atF f) (j == .one) (z.toSignal.eligible k))).trans
    (hz.at_cut hm j)

end Paid
end R65.Rate
