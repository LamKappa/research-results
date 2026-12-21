import Word3.ResolveStage

/-! Bounds on the actual runs. The carry driver starts from the physical
rank output, decoded columns, and base arrays. The terminal starts
from all blocks. Upstream production and the outer loop are separate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {X : Type} {O W R : Prepare.Data T w → ℕ}

theorem allowance_charge (u : Prepare.Data T w) (j : ℕ) :
    charge u.n (allowance u) j ≤ (21*Scale.factor j)*u.z^26790403 := by
  have h := u.fitted.charge (t:=allowance u) (i:=26790402) (A:=20) le_rfl j
  rw [show 26790402+1=26790403 by decide] at h
  exact h

theorem Addresses.execute (a : Addresses O W R)
    (U : X → Prepare.Data T w) (I : (x : X) → Fin (carries κ (U x).n)) :
    ∃ (code : Code) (endAt word j : ℕ), ∀ {x D r},
      Init (stage U I O W R) x D r endAt word →
      ∃ y t, Run D.input D.length D.words D.limit code r y t ∧
        t ≤ (21*Scale.factor j)*(U x).z^26790403 ∧
        DoneAt (U x) (I x) (R (U x)) D r y := by
  obtain ⟨c,s,d,j,run⟩ := a.run U I
  refine ⟨c,s,d,j,?_⟩
  intro x D r h
  exact (run h).le (allowance_charge (U x) j)

theorem execute_final (base : NatFast (Setup.source T w) R) :
    ∃ (code : Code) (endAt word j : ℕ), ∀ {u D r},
      Init (terminal R) u D r endAt word →
      ∃ y t, Run D.input D.length D.words D.limit code r y t ∧
        t ≤ (13*Scale.factor j)*u.z^16000001 ∧ u.inst.Answers y := by
  obtain ⟨c,s,d,j,run⟩ := finish base
  refine ⟨c,s,d,j,?_⟩
  intro u D r h
  exact (run h).le (final_charge u j)

theorem placed (u : Prepare.Data T w) (W R : ℕ)
    (sep : W + u.z^16000002 ≤ R) :
    stop W u.n ≤ R ∧ need u R ≤ R + u.z^16000001 := by
  rw [stop_eq]
  exact ⟨(Nat.add_le_add_left (work_small u) _).trans sep,archive_small u R⟩

end Word3.Resolve
