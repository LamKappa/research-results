import Candidate.Offline2087.FieldRoot
import Candidate.Offline2087.InputCost
import Candidate.Offline2087.ListProgram
import Candidate.BitDrive
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Blocks
open scoped Offline2087.Program


theorem ceiling : Ready Case.total source (fun i => upper i.inp) := by
  have a := data_reduced
  have p := a.dates.peak.same (a':=fun i => lastDate (core i.inp))
    (fun i => latest_eq _ _)
  have root : Calc Case.total source (fun i => (none : SiteOf i.inp)) := PT.const a.dist.input .tip
  have t := (tour_fast a).map (fun _ v => some v) (fun x _ => x.some)
  have w := Program.via (a.dim.fares a.dist) root t
  have d := input_fields.shadow
  have c : Ready Case.total source (fun i => depot i.inp) := d.latest
    (x:=fun _ => none) (d.dist.const 0)
  exact (p.ratAdd w).ratMax c

def pos (i : Case) := decide (0<upper i.inp)
abbrev Live := {i : Case // pos i=true}
def input (j : Live) : Input j.val.n := j.val.inp
def length (j : Live) := j.val.total
def data (j : Live) := source j.val
theorem positive (j : Live) : 0<upper (input j) := of_decide_eq_true j.property
theorem records : Access length data (fun j => coreN (input j))
    (fun j => (core (input j)).d) (fun j => (core (input j)).r) :=
  data_reduced.reindex Subtype.val
theorem scale : Ready length data (fun i => timeGrid (input i)) :=
  (ceiling.reindex Subtype.val).ratDiv ((ceiling.reindex Subtype.val).const bucket)
theorem stride : Ready length data (fun i => stepSize (input i)) :=
  scale.ratDiv (records.dim.value.ofNat.ratAdd (scale.const 1))

theorem travel : Apply length data (fun i => fare (priced (input i) (positive i))) := by
  intro J y k v ctx a
  have d := records.pull k ctx
  have t := d.price (x:=fun j => (v j).1) (y:=fun j => (v j).2) a.fst.tag a.snd.tag
  have u := t.ratDiv (stride.pull k ctx)
  exact u.ratNeg.floor.intNeg.ofInt.calc.same (fun j => by
    simp only [priced,OnlineRTSP.Network.fare,ticket,Rat.ceil_eq_neg_floor_neg])

theorem deadline : Apply length data
    (fun i => release (core (input i))) := by
  intro J y k v ctx a
  have m := (records.pull k ctx).stamp (x:=v) a.tag
  exact m.calc.same (fun j => by cases v j <;> rfl)

theorem due (m : Nat) : Apply length data
    (fun i (x : SiteOf (input i)) => firstAllowed m (timeGrid (input i)) (release (core (input i)) x)) := by
  intro J y k v ctx a
  exact first_allowed_code m (scale.pull k ctx) (deadline k v ctx a).use
end Offline2087.Root
