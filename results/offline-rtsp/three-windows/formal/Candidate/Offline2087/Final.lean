import Candidate.Offline2087.RTime
import Candidate.Offline2087.SecondResult

/-! A single statement for the bit-complexity, exact trace, physical
closure, rational optimum, and all real-time comparisons. -/
namespace Offline2087
open OnlineRTSP
open Completion (embed)

def Delivers (f : Algorithm) :=
  ∃ (vm : Machine) (p q : Poly), ∀ (n : Nat) (d : Data n) (r : Calendar n)
      (dates : ∀ i, 0≤r i),
    let jobsInOrder := f ⟨n,⟨d,r,dates⟩⟩
    let physical := direct d r none 0 jobsInOrder
    let A := finish d r none 0 jobsInOrder
    let plan := Bit.writePlan (schedule d r none 0 jobsInOrder)
    ∃ ticks : Nat,
      vm.Sends (encodeInput d r) ticks plan ∧
      (∀ t out, vm.Sends (encodeInput d r) t out → t=ticks ∧ out=plan) ∧
      plan.length≤ticks ∧ ticks≤p.atN (inputBits d r) ∧ ticks≤q.atN (digitCount d r) ∧
      Full jobsInOrder ∧ Feasible d r physical ∧ jobs physical=jobsInOrder ∧
      arrive d (start n) physical=⟨none,A⟩ ∧
      Trace d r none 0 jobsInOrder (readTape plan) physical A ∧
      (readTape plan).map Prod.snd=jobsInOrder.map (fun i => i.val+1) ++ [0] ∧
      (readTape plan).getLast?=some (A,0) ∧
      (∀ i : Fin n, ∀ t, (t,i.val+1) ∈ readTape plan → r i≤t) ∧
      (∃ w, Feasible d r w ∧ elapsed d w=OPT d r) ∧
      (∀ w, Feasible d r w →
        OPT d r≤elapsed d w ∧ 8000000000*A≤16695661739*elapsed d w) ∧
      Time.Run d r none (embed 0) jobsInOrder (embed A) ∧
      Time.FeasibleTime d r (embed (OPT d r)) ∧
      (∀ e, Time.FeasibleTime d r e →
        embed (OPT d r)≤e ∧ embed A ≤ embed (16695661739/8000000000)*e) ∧
      A≤(16695661739/8000000000:Rat)*OPT d r ∧
      (OPT d r=0 → A=0) ∧
      (0<OPT d r → A < (2087/1000:Rat)*OPT d r)

set_option maxHeartbeats 800000 in
theorem delivers {f : Algorithm} (proof : Certifies f) : Delivers f := by
  obtain ⟨vm,p,h⟩ := proof
  refine ⟨vm,p,p.substP (3*Poly.var+1),?_⟩
  intro n d r dates order path time plan
  let j : Case := ⟨n,⟨d,r,dates⟩⟩
  obtain ⟨k,s,e,t,v,a,b⟩ := h j
  have run : vm.Sends (encodeInput d r) k plan := s
  have q : time≤factor*OPT d r := a
  have ok : Feasible d r path := v.1
  have eq : jobs path=order := v.2.1
  have u : Full order := by rw [←eq];exact ok.2.2
  have rows : readTape plan=schedule d r none 0 order := decode_rows _
  have z := service_stamps d r none 0 order
  rw [←rows] at z
  obtain ⟨w,m⟩ := Time.attained d r
  refine ⟨k,run,fun _ _ b => b.unique run,run.writes,e,?_,u,ok,eq,v.2.2,t,
    z.1,z.2.1,z.2.2,((true_optimum d r _).mp rfl).1,fun x l => ⟨OPT_le l,b x l⟩,
    Time.run_finish ..,w,?_,q,?_,?_⟩
  · rw [Poly.subst_eval]
    exact Nat.le_trans e (p.mono (input_length d r).2)
  · intro e c
    have first := (Completion.reflects ..).mpr q
    rw [Time.embed_mul] at first
    exact ⟨m _ c,Completion.le_trans first (Time.nonnegative_scale factor
      (by decide +kernel) (m e c))⟩
  · intro zero
    rw [zero,Rat.mul_zero] at q
    exact Rat.le_antisymm q (show 0≤time from by
      have h := finish_future d r none 0 order
      rw [d.diag,Rat.zero_add] at h;exact h)
  · intro pos
    have k := Rat.mul_lt_mul_of_pos_right (show factor<(2087/1000:Rat) by decide +kernel) pos
    grind

/-- Main theorem, including the full same-run statement. -/
theorem three_windows : Delivers threeWindows := delivers threeWindows_spec

/-- Appendix F, including the full same-run statement. -/
theorem descendant_variant : Delivers withDescendants := delivers alternate
end Offline2087
