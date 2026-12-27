import Candidate.Offline2087.AllCandidates

namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Blocks
open scoped Offline2087.Program

local instance clientsId (n : Nat) : Program.Indexed (Site n) := ⟨sites n,all_sites⟩

theorem events_code (m : Nat) :
    Apply length data (fun j (q : Road m (input j) × Tag m (input j)) =>
      events (input j) (positive j) q.1 q.2) := by
  intro J y k x ctx p
  have d := (context m).pull k ctx
  have matrix := select_code p.fst p.snd.fst
  have visits := p.snd.snd.cons (d.points.euler p.snd.snd matrix)
  have raw := visits.flatMap (fun _ z => z.toList) (fun v _ => v.optionList)
  have rank := d.rank p.snd.fst
  apply raw.filter (fun j v => decide
    (Blocks.rank (scene m (k j)) ((scene m (k j)).due (some v)) ≤
      Blocks.rank (scene m (k j)) (x j).2.1))
  intro z v env
  have f := d.pull Visit.i env
  exact (f.rank (f.due.atArg v.some)).le (rank.pull Visit.i env)

theorem reports (m : Nat) :
    Apply length data (fun j (q : Road m (input j) × List (Tag m (input j))) =>
      report (input j) (positive j) q.1 q.2) := by
  intro J y k x ctx p
  have goals := records.dim.finList.pull k ctx
  have l := p.snd.flatMap (fun j => events (input (k j)) (positive (k j)) (x j).1)
    (fun v e => (((events_code m).pull k ctx).pull Visit.i e).atArg ((p.fst.pull Visit.i e).pair v))
  exact goals.record l

theorem restored (m : Nat) :
    Apply length data (fun j (q : Road m (input j) × List (Tag m (input j))) =>
      restore (input j) (report (input j) (positive j) q.1 q.2)) := by
  intro J y k q ctx t
  have w := reports m k q ctx t
  have x := input_fields.shadow.reindex (fun j : Live => j.val)
  exact unpack_fast (x.pull k ctx) w

attribute [local irreducible] Blocks.rows
set_option maxHeartbeats 700000 in
theorem output_code (m : Nat) : Calc length data (fun i => output m (input i) (positive i)) := by
  have v := generate m
  have l := catalogue_code m
  have u := restored m
  apply v.flatMap (fun j h => (catalogue m (input j)).map
    (fun x => restore (input j) (report (input j) (positive j) h x)))
  intro y h ctx
  apply (l.pull Visit.i ctx).map
  intro z x c
  have g := ((u.pull Visit.i ctx).pull Visit.i c).atArg ((h.pull Visit.i c).pair x)
  exact g

theorem menu_code (m : Nat) : Calc Case.total source (Root.menu m) := by
  have q : Ready Case.total source Root.pos := (ceiling.const 0).ratLt ceiling
  have nil : Calc Case.total source (fun i => ([] : List (List (Fin i.n)))) :=
    PT.const input_code.input .tip
  apply Calc.byCase q
  · apply (nil.pre Subtype.val).same
    intro i
    rw [Root.menu,dite_eq_right (of_decide_eq_false i.property)]
  · apply (output_code m).same
    intro i
    rw [Root.menu,dite_eq_left (show 0<upper i.val.inp from positive i)]
    rfl
end Offline2087.Root
