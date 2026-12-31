import BOne.GridProgram
import BOne.SheetPut

/-! Instantiate the actual grid program at every layer triple and
return both local procedures required by the original caller. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 8900
set_option synthInstance.maxSize 16384
namespace BOne.Window.Board
open Word3 Word3.Ram BOne.Arrays
variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}
local notation "V" => Board T w U cut
local notation "G" => Grid T w U cut

theorem sheets (A : Size.Plan T.settings) (e : k = A.stride) (large : minimum p ≤ cut) :
    Sheets T w U cut := by
  refine ⟨large,fun i => save i large ?_⟩
  let n := fun b : V => b.r.n
  let s := fun b : V => b.r.depth
  have nest (b : V) : s b = A.depth (n b) :=
    b.r.rounded.trans ((congrArg (fun j => Size.blocks p m j Size.invSlack (n b)) e).trans
      (A.aligned (n b)).symm)
  have big (b : V) : 100 ≤ Size.level p m (s b) :=
    (by decide : 100 ≤ 100000000).trans b.r.x.ready.size.zbig
  have pos (b : V) : 0 < s b := b.r.x.ready.size.spos
  exact A.evaluator (s:=s) (n:=n) (ready_data i) nest big pos

end BOne.Window.Board

namespace BOne.Size.Plan
open Word3
variable {κ p m : ℕ} [Fact p.Prime] {T : Parameters κ p m flagSize truncation}
  (A : Plan T)

def rig : Setup.Rig κ p m A.stride := ⟨T,A.stride_pos⟩

theorem machines (w : ℕ) : Nonempty (Caller.Devices A.rig w) := by
  have h := Window.Board.sheets (T:=A.rig) (w:=w) (U:=Main.U κ p w)
    (cut:=Window.minimum p) A rfl le_rfl
  exact Window.Board.users (Window.Board.compiled h)

include A in
theorem checked_program (w : ℕ) :
    ∃ (c : Ram.Code) (d C : ℕ), 0 < d ∧ 0 < C ∧ Dispatch.Checked c κ w d C := by
  obtain ⟨D⟩ := A.machines w
  exact Main.linked _ _ D.trials D.terminal

end BOne.Size.Plan
