import Word3.MainBoot

/-! The cutoff contains only constants of the input class and the
compiled program. The same literal program now starts at the zero store
and returns all original-position answers within both resource bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}

theorem large (S : Setup.Startup T w) (P : Program T w) :
    ∃ cutoff, Entry.LargeRun (code S P) κ w (degree S P) cutoff (Scale.unit m k)
      (uniform S.work P.clock) 11 := by
  obtain ⟨b,hb⟩ := core_cutoff T w
  obtain ⟨c,hc⟩ := column_cutoff T w
  refine ⟨Scale.cutoff κ m k + b + c + P.N + P.K + reserve S P,⟨?_⟩⟩
  intro n hn x hx
  have cut : Scale.cutoff κ m k ≤ n := by omega
  have bound : reserve S P ≤ n+2 := by omega
  let d : Prepare.Data T w := ⟨n,x,cut,hx,reserve S P,bound⟩
  have dn : d.n = n := rfl
  have enoughBase : 20 ≤ Setup.front d := by
    change 20 ≤ 18+reserve S P
    unfold reserve
    omega
  let u : Input T w P.N P.K :=
    ⟨d,by omega,by omega,hb d (by omega),hc d (by omega),enoughBase⟩
  obtain ⟨y,t,actual,answers,ticks⟩ := run S P u rfl
  have mem := enough u.x
  exact ⟨u.x.z,volume u.x,t,y,u.x.fitted,mem.1,capacity S P u,actual,
    mem.2,answers,ticks,peak u⟩

theorem solve (T : Routes.Kit κ p m k) (w : ℕ) :
    ∃ (c : Code) (d C : ℕ), 0 < d ∧ 0 < C ∧ Solves c κ w d C := by
  obtain ⟨S⟩ := Setup.cold T w
  obtain ⟨P⟩ := program T w
  obtain ⟨u,h⟩ := large S P
  obtain ⟨d,C,hd,hC,run⟩ := Entry.wrap h
  exact ⟨Entry.program u (code S P),d,C,hd,hC,run⟩

end Word3.Main
