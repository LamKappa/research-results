import BOne.MainBoot
import BOne.SwitchBudget

/- Adapted from Word3/MainLarge.lean in W1 for the B1 integer design. -/

/-! The cutoff contains only constants of the input class and the
compiled program. The uniform calls to both emitters must be provided first.
This conditional assembly includes their step and memory budgets. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}

theorem large (S : Setup.Startup T w) (P : Program T w) :
    ∃ cutoff, BOne.Dispatch.Large (code S P) κ w (degree S P) cutoff
      (uniform S.work P.clock) 11 := by
  obtain ⟨b,hb⟩ := core_cutoff T w
  obtain ⟨c,hc⟩ := column_cutoff T w
  refine ⟨BOne.Dims.cutoff κ p m k + b + c + P.N + P.K + reserve S P,⟨?_⟩⟩
  intro n hn x hx
  have cut : BOne.Dims.cutoff κ p m k ≤ n := by omega
  have bound : reserve S P ≤ n+2 := by omega
  let d : BOne.Setup.Data T w := ⟨n,x,cut,hx,reserve S P,bound⟩
  have dn : d.n = n := rfl
  have enoughBase : 20 ≤ Setup.front d := by
    change 20 ≤ 18+reserve S P
    unfold reserve
    omega
  let u : Input T w P.N P.K :=
    ⟨d,by omega,by omega,hb d (by omega),hc d (by omega),enoughBase⟩
  obtain ⟨y,t,actual,answers,ticks⟩ := run S P u rfl
  have mem := enough u.x
  exact ⟨u.x.z,volume u.x,t,y,u.x.fitted.level_gt,u.x.fitted.lower_grid,u.x.fitted.upper_grid,mem.1,capacity S P u,actual,
    mem.2,answers,ticks,peak u⟩

theorem linked (T : BOne.Setup.Rig κ p m k) (w : ℕ)
    (E : TrialSource T w) (A : Terminal T w (U κ p w)) :
    ∃ (c : Code) (d C : ℕ), 0 < d ∧ 0 < C ∧ BOne.Dispatch.Checked c κ w d C := by
  obtain ⟨S⟩ := Setup.cold T w
  obtain ⟨P⟩ := program T w E A
  obtain ⟨u,h⟩ := large S P
  obtain ⟨d,C,hd,hC,r⟩ := BOne.Dispatch.attach h
  exact ⟨Entry.program u (code S P),d,C,hd,hC,r⟩

end BOne.Main
