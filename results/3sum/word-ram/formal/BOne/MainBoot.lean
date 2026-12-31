import BOne.MainRates

/- Adapted from Word3/MainBoot.lean in W1 for the B1 integer design. -/

/-! Link a fixed cold start and a fixed main program. The value written
to register 17 is a literal chosen before the input. The calculated
word degree covers both programs and the entire work arena. -/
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

variable (S : Setup.Startup T w) (P : Program T w)

def reserve := 2 + S.scratch + P.stop

def degree := 6 + S.degree + P.degree

def code := Code.seq (Setup.start (reserve S P) S.program) P.code

def system (u : Input T w P.N P.K) :=
  device u.x.inst u.x.n (volume u.x) (limit u.x.n (degree S P))

theorem capacity (u : Input T w P.N P.K) :
    volume u.x ≤ limit u.x.n (degree S P) :=
  (volume_word u.x u.core).trans (Entry.mono _ (by unfold degree;omega))

theorem init (u : Input T w P.N P.K) (base : u.x.base = reserve S P)
    (r : (Setup.live T w).ready u.x (system S P u) s)
    (safe : Ram.Fits (limit u.x.n (degree S P)) s) :
    Init (board T w P.N P.K) u (system S P u) s P.stop P.degree := by
  have free : P.stop ≤ Setup.front u.x := by
    unfold Setup.front
    rw [base]
    exact (Nat.le_add_left ..).trans (Nat.le_add_left ..)
  exact ⟨⟨r,le_rfl⟩,free,(Setup.front_tail u.x).trans (u.core.trans (total_space _)),
    capacity S P u,Entry.mono _ (by unfold degree;omega : P.degree ≤ degree S P),safe⟩

theorem run (u : Input T w P.N P.K) (base : u.x.base = reserve S P) :
    ∃ y t, Run (u.x.inst.tape u.x.n) (inputWords u.x.n) (volume u.x)
      (limit u.x.n (degree S P)) (code S P) zero y t ∧
      u.x.inst.Answers y ∧ t ≤ uniform S.work P.clock*u.x.z^BOne.Size.billTime := by
  have room : S.scratch ≤ u.x.base := by rw [base];unfold reserve;omega
  obtain ⟨s,t₁,startup,setupTime,safe,ready⟩ :=
    S.run u.x (volume u.x) (limit u.x.n (degree S P)) room
      (u.core.trans (total_space u.x)) (capacity S P u)
      (Entry.mono _ (by unfold degree;omega))
  obtain ⟨y,t₂,execution,runTime,answers⟩ := P.run (init S P u base ready safe)
  rw [base] at startup
  exact ⟨y,_,.seq startup execution,answers,combined u S.work P.clock setupTime runTime⟩

end BOne.Main
