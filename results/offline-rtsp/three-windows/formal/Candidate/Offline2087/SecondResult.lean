import Candidate.Offline2087.SecondCases
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Blocks
open scoped Offline2087.Program

local instance numberedSites (n : Nat) : Program.Indexed (Site n) := ⟨sites n,all_sites⟩
def candidatesF (m : Nat) (j : Live) :=
  Blocks.secondRows (scene m j) (dimension m (input j)) (m+1)
    (Blocks.capacity (scene m j)) (2*(m+1)) (fun _ => true)

theorem generateF (m : Nat) : Calc length data (candidatesF m) := by
  have r := (context m).uniformF (fun j => normal m (input j) (positive j))
    (dimension_code m) (context m).cap (m+1) (2*(m+1))
  have all : Calc length data (fun j => fun _ : SiteOf (input j) => true) :=
    Program.mask (context m).index (fun ⦃_ _⦄ _ _ ctx _ => (ctx.const true).calc)
  exact r.atArg all

attribute [local irreducible] Blocks.secondRows
set_option maxHeartbeats 700000 in
theorem output_codeF (m : Nat) : Calc length data (fun i => outputF m (input i) (positive i)) := by
  have v := generateF m
  have l := catalogue_code m
  have u := restored m
  apply v.flatMap (fun j h => (catalogue m (input j)).map
    (fun x => restore (input j) (report (input j) (positive j) h x)))
  intro y h ctx
  apply (l.pull Visit.i ctx).map
  intro z x c
  have g := ((u.pull Visit.i ctx).pull Visit.i c).atArg ((h.pull Visit.i c).pair x)
  exact g

theorem menu_codeF (m : Nat) : Calc Case.total source (Root.menuF m) := by
  have q : Ready Case.total source Root.pos := (ceiling.const 0).ratLt ceiling
  have nil : Calc Case.total source (fun i => ([] : List (List (Fin i.n)))) :=
    PT.const input_code.input .tip
  apply Calc.byCase q
  · apply (nil.pre Subtype.val).same
    intro i
    rw [Root.menuF,dite_eq_right (of_decide_eq_false i.property)]
  · apply (output_codeF m).same
    intro i
    rw [Root.menuF,dite_eq_left (show 0<upper i.val.inp from positive i)]
    rfl
end Offline2087.Root

namespace Offline2087
/-- The optional price in Appendix F, used instead of (4) on every
long unit call. The same bound and the same original output conventions hold. -/
def withDescendants : Algorithm := selectPlan (Root.menuF 999999)
theorem alternate_grid {m : Nat} (h : m+1=1000000) :
    Certifies (selectPlan (Root.menuF m)) :=
  root_to_machine (Root.menu_codeF m) (Root.represents_allF h)
theorem alternate : Certifies withDescendants :=
  alternate_grid (m:=999999) rfl
end Offline2087
