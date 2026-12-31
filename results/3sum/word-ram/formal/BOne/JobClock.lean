import BOne.EmitterContract

/-! Projection code at a uniform rate for a given fixed emitter
instruction tree. Keep the size and grid variable until the last
specialization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
namespace BOne.Physical.Task
open Word3 Word3.Ram Word3.Rank.Deploy
variable {κ p m k g q B : ℕ} [Fact p.Prime]
local notation "Batch" => Task p m k B κ g q

theorem grant (K v : ℕ) (c : Code) :
    ∃ d u, ∀ j : Batch, ∀ (w : ℕ) (src : Store),
    u ≤ j.n → (j.n+2)^d ≤ w → j.job.Given src → Ram.Fits w src →
    j.Paid src w K c (charge j.n (j.z^steps) v) →
    ∃ out t, Run (j.x.tape j.n) (inputWords j.n) (j.z^span) w
        (code p k B κ K c) src out t ∧
      t ≤ charge j.n (j.z^(steps+2)) 0 ∧ j.job.Regions (j.z^span) w ∧ j.Effects src out w := by
  have h : Clock (fun j : Batch => j.n) (amount steps)
      (fun j => charge j.n (j.z^steps) v) := ⟨v,fun _ => le_rfl⟩
  obtain ⟨d,u,z⟩ := uniform (K:=K) (emit:=c) h
  obtain ⟨d',u',hz⟩ := ready_for (p:=p) (m:=m) (k:=k) (B:=B) (κ:=κ) (g:=g) (q:=q) K
  refine ⟨max d d',max u u',?_⟩
  intro j w y hn hw he hs a
  have ready := hz j w ((le_max_right ..).trans hn)
    ((raised (size_two _) (le_max_right ..)).trans hw)
  obtain ⟨out,t,r,fee,f⟩ := z j w y ((le_max_left ..).trans hn)
    ((raised (size_two _) (le_max_left ..)).trans hw) he hs a
  refine ⟨out,t,r,?_,ready.fit.toFits.regions j.valid,f⟩
  rw [charge,pow_zero,mul_one]
  exact fee.trans (Nat.le_succ _)

end BOne.Physical.Task
