import BOne.MainInstalled
import BOne.MainProject

/-! Combine the collision bitmap and the final weighted cell calls.
Read only the first occurrence at a given target value. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
namespace BOne.Main
open Word3 Word3.Ram Word3.Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
variable (x : Setup.Data T w) (q : Mask x)

theorem selected_tag :
    Rank.tags (J x q).D (selected x q) =
      BOne.Seed.tag T x.inst (Dims.outer p m k x.n) (Dims.base κ) (x.n^κ) q := by
  rw [expanded]
  simp only [J,Setup.job,Physical.Task.final,Setup.Data.turn,Physical.Task.job,Job.D,
    Setup.Data.physical,Setup.Data.copies,Setup.Data.dim,Physical.Source.s,Physical.Source.d,
    Dims.outer,Dims.base,Dims.internal,Size.blocks,BOne.Seed.tag,Rank.selectedTags,
    Dims.highRows,Dims.lowRows,Dims.colorRows]

theorem job_corrected (site : ℕ) (s : Store) (t : terms x)
    (given : (J x q).returnedFixed (selected x q) site (left x q t) (right x q t) s) :
    Columns.Corrected x.inst (Bins.primary x.inst.C) (Bins.columns T x.inst x.n q) t site s := by
  intro i hi e
  have h := given i (Last.primary x.inst i (Bins.primary_ok x.inst) hi) e
  rw [Nat.add_assoc] at h
  have a := Last.masked x.inst (J x q).D (selected x q) rfl rfl (x.inst.C i) e
    (Columns.left x.inst (Dims.base κ) (x.n^κ) t) (Columns.right x.inst (Dims.base κ) (x.n^κ) t)
  rw [selected_tag] at a
  exact h.trans a

end BOne.Main
