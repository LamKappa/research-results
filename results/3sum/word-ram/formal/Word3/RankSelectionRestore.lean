import Word3.RankSelectionRun

/-! Lift the selector's retained local inputs back to the shared
preparation state. Only the dictionary and first-target regions
preceding the relocated job need preservation by the caller. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2300
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Word3.Setup.Selection
open Probe.Axes Rank.Deploy
variable {κ p m k g : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

private theorem restore_list {x : Prepare.Data T g} {y : Ram.Store} {i n : ℕ}
    {v : Fin n → ℤ} (h : Primaries (Ram.Relocate.view (Setup.ranks x) y)
      (header rankOrder+i) (reps rankOrder+i*x.n) v) :
    Primaries y (totals i x) (listAt i x) v := by
  refine ⟨h.1,?_⟩
  intro j
  have e := h.2 j
  rw [Ram.Relocate.view,←Nat.add_assoc] at e
  exact e

theorem restore {x : Prepare.Data T g} {q : Carry.Pattern (Scale.internal κ x.n)}
    {s y : Ram.Store} (h : Setup.common x s)
    (pre : ∀ i, Setup.front x ≤ i → i < Setup.ranks x → y i = s i)
    (given : (Setup.job x q).Given (Ram.Relocate.view (Setup.ranks x) y))
    (stored : Probe.Link.Launch.Stored x q (Ram.Relocate.view (Setup.ranks x) y)) :
    Setup.common x y := by
  refine ⟨stable T g 7 h.1 (fun i lo hi => pre i lo (hi.trans_le (bank_le x))),
    ⟨rep_live T g h.2.1.1 (fun i lo hi => pre i ((bank_low x 7).trans lo) hi),?_⟩,?_⟩
  · dsimp only [job,Job.Given] at given
    refine ⟨restore_list (i:=0) ?_,restore_list (i:=1) ?_,restore_list (i:=2) given.1.target⟩
    · simpa only [Nat.zero_mul,Nat.add_zero] using given.1.left
    simpa only [Nat.one_mul] using given.1.right
  intro i j
  have e := stored i j
  rw [Ram.Relocate.view,←Nat.add_assoc,←Nat.add_assoc] at e
  exact e

end Word3.Setup.Selection
