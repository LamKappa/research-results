import BOne.FindStage

/- Adapted from Word3/ResolveResult.lean in W1 for the B1 integer design. -/

/-! Bounds on the actual runs. The carry driver starts from the physical
rank output, decoded columns, and base arrays. The terminal starts
from all blocks. Upstream production and the outer loop are separate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X : Type} {O W R : BOne.Setup.Data T w → ℕ}

theorem allowance_charge (u : BOne.Setup.Data T w) (j : ℕ) :
    charge u.n (allowance u) j ≤ (21*BOne.Dims.factor j)*u.z^(elapsedBits+1) := by
  have h := u.fitted.charge (t:=allowance u) (i:=elapsedBits) (A:=20) le_rfl j
  exact h

theorem Addresses.execute (a : Addresses O W R)
    (U : X → BOne.Setup.Data T w) (I : (x : X) → Fin (carries κ (U x).n)) :
    ∃ (code : Code) (endAt word j : ℕ), ∀ {x D r},
      Init (stage U I O W R) x D r endAt word →
      ∃ y t, Run D.input D.length D.words D.limit code r y t ∧
        t ≤ (21*BOne.Dims.factor j)*(U x).z^(elapsedBits+1) ∧
        DoneAt (U x) (I x) (R (U x)) D r y := by
  obtain ⟨c,s,d,j,run⟩ := a.run U I
  refine ⟨c,s,d,j,?_⟩
  intro x D r h
  exact (run h).le (allowance_charge (U x) j)

theorem execute_final (base : NatFast (Setup.source T w) R) :
    ∃ (code : Code) (endAt word j : ℕ), ∀ {u D r},
      Init (terminal R) u D r endAt word →
      ∃ y t, Run D.input D.length D.words D.limit code r y t ∧
        t ≤ (13*BOne.Dims.factor j)*u.z^(Dims.reserve+1+1) ∧ u.inst.Answers y := by
  obtain ⟨c,s,d,j,run⟩ := finish base
  refine ⟨c,s,d,j,?_⟩
  intro u D r h
  exact (run h).le (final_charge u j)

theorem placed (u : BOne.Setup.Data T w) (W R : ℕ)
    (sep : W + u.z^(Dims.reserve+1+1+1) ≤ R) :
    stop W u.n ≤ R ∧ need u R ≤ R + u.z^(Dims.reserve+1+1) := by
  rw [stop_eq]
  exact ⟨(Nat.add_le_add_left (work_small u) _).trans sep,archive_small u R⟩

end BOne.Resolve
