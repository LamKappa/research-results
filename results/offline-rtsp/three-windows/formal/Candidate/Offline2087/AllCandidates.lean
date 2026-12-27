import Candidate.Offline2087.FinalMenu
import Candidate.Offline2087.BoundInput
import Candidate.Offline2087.LocalCode

namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Blocks
open scoped Offline2087.Program

local instance labels (n : Nat) : Program.Indexed (Site n) := ⟨sites n,all_sites⟩
def scene (m : Nat) (j : Live) := field m (input j) (positive j)
def candidates (m : Nat) (j : Live) :=
  Blocks.rows (scene m j) (dimension m (input j)) (m+1)
    (Blocks.capacity (scene m j)) (2*(m+1)) (fun _ => true)

theorem numbered (m : Nat) : Pool length data (fun _ => List.finRange (m+1)) :=
  ⟨(scale.const (List.finRange (m+1))).calc,fun _ => List.mem_finRange⟩

theorem context (m : Nat) :
    Ctx length data (fun _ => Color m) (fun j => SiteOf (input j)) (scene m) :=
  ⟨records.dim.pool,numbered m,records.dim.pool,due m,travel⟩

theorem count : Unary length data (fun j => coreN (input j)+1) :=
  records.dim.plus (v:=fun _ => 1) (scale.const [()])

theorem dimension_code (m : Nat) : Unary length data (fun j => dimension m (input j)) :=
  Unary.times (u:=fun _ => m+1) (scale.const (List.replicate (m+1) ())) count

theorem generate (m : Nat) : Calc length data (candidates m) := by
  have r := (context m).uniform (fun j => normal m (input j) (positive j))
    (dimension_code m) (context m).cap (m+1) (2*(m+1))
  have all : Calc length data (fun j => fun _ : SiteOf (input j) => true) :=
    Program.mask (context m).index (fun ⦃_ _⦄ _ _ ctx _ => (ctx.const true).calc)
  exact r.atArg all

theorem catalogue_code (m : Nat) : Calc length data (fun i => catalogue m (input i)) :=
  Program.allWords (context m).tags (m+1)

end Offline2087.Root
