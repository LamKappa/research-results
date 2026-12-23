import Candidate.MachineAllot
import Candidate.LoopIncrease
import Candidate.FullScale
import Candidate.PublicRefill
namespace OnlineRTSP.Listing
open Bit Network Stack Enclose

structure Call where
  n : Nat
  data : Data n
  center : Site n
  group : List (Site n)
  waiting : List (Site n)
  terminal : Bool
  first : Rat
  total : Rat
  clock : Rat
  credit : Rat
  basis : Rat
  good : Refill.Standing (sites n) group waiting center
  strict : ∀ x y, (geometry data).d x y=0 → x=y
  scope : Current total clock credit basis 0

namespace Call
def play (p : Call) (g : Book) (π : Site p.n → Rat) :=
  allot g (geometry p.data) (sites p.n) p.center π p.terminal p.waiting p.first
    p.total p.clock p.credit p.basis

def shown {V : Type} (t : Rat) (v : Output V) :=
  (Drive.throughTime t v.1.2.1,if v.1.1≤t then some v else none)

variable {g : Book}
theorem priced (p : Call) (π : Site p.n → Rat) :
    Current p.total p.clock p.credit p.basis
      (Refill.quote (geometry p.data) (sites p.n) p.center p.waiting π p.first) :=
  ⟨p.scope.valid,p.scope.active,p.scope.remaining,p.scope.limited,p.scope.credit,
    (p.good.measured _ _ _).1⟩

theorem visit (p : Call) (f : ClosedBook g) (π : Site p.n → Rat) :
    Served (geometry p.data) (sites p.n) p.group p.center p.waiting π p.first
      p.terminal 0 p.total p.clock p.credit p.basis (p.play g π) :=
  allocated f p.strict p.good (p.priced π) p.terminal

theorem stable (p : Call) (f : ClosedBook g) {π τ : Site p.n → Rat} {t : Rat}
    (seen : Drive.See π τ t) : shown t (p.play g π)=shown t (p.play g τ) := by
  have a : Matches t (p.play g π) (p.play g τ) :=
    allot_known f p.strict p.good (p.priced π) p.terminal seen
  by_cases back : (p.play g π).1.1≤t
  · rw [a.2 back]
  · have no : ¬(p.play g τ).1.1≤t := by
      intro v
      have w : Matches t (p.play g τ) (p.play g π) :=
        allot_known f p.strict p.good (p.priced τ) p.terminal seen.reverse
      rw [w.2 v] at v;contradiction
    simp only [shown,ite_eq_right back,ite_eq_right no,a.1]

end Call

structure Snapshot where
  p : Call
  π : Site p.n → Rat
  now : Rat

namespace Snapshot
def wire (v : Snapshot) :=
  (((List.replicate v.p.n (),distances v.p.data),(v.p.center,v.p.waiting,v.p.terminal)),
    ((v.p.first,v.p.total,v.p.basis),(v.p.clock,v.p.credit),v.now,
      Stored.save (sites v.p.n) (fun x => if v.π x≤v.now then some (v.π x) else none)))
def size (v : Snapshot) := Bit.width v.wire
def source (v : Snapshot) := encode v.wire
def view (g : Book) (v : Snapshot) := Call.shown v.now (v.p.play g v.π)

theorem compute {N : Snapshot → Nat} {Z : Snapshot → Expr} (u : Calc N Z wire) (g : Book) :
    Calc N Z (fun v => v.p.play g (Refill.mask v.π v.now)) := by
  have dim : Unary N Z (fun v => v.p.n) := u.fst.fst.fst.use
  have matrix : Ready N Z (fun v => distances v.p.data) := u.fst.fst.snd.use.same (fun _ => rfl)
  have f : Apply N Z (fun v => fare (geometry v.p.data)) :=
    Unary.fares (I:=Snapshot) (n:=N) (s:=Z) (m:=fun i => i.p.n) (d:=fun i => i.p.data) dim matrix
  have dates := dim.pool.lookup (f:=fun v x => if v.π x≤v.now then some (v.π x) else none)
    u.snd.snd.snd.snd (u.code.const (none : Option Rat)).calc
  have stamp : Ready N Z now := u.snd.snd.snd.fst.use
  have visible : Apply N Z (fun v => Refill.mask v.π v.now) := by
    intro A z p x ctx q
    have past := dates p x ctx q
    have later := (stamp.pull p ctx).ratAdd (ctx.const 1)
    exact (past.getD later.calc).same (fun _ => by dsimp only [Refill.mask];split <;> rfl)
  exact Pool.allot (I:=Snapshot) (N:=N) (s:=Z) (V:=fun i => Site i.p.n)
    (pool:=fun i => sites i.p.n) (d:=fun i => geometry i.p.data)
    (π:=fun i => Refill.mask i.π i.now) (o:=fun i => i.p.center) (left:=fun i => i.p.waiting)
    (time:=fun i => i.p.first) (mode:=fun i => i.p.terminal) (R:=fun i => i.p.total)
    (r:=fun i => i.p.basis) (b:=fun i => i.p.clock) (H:=fun i => i.p.credit)
    dim.pool f visible u.fst.snd.fst u.fst.snd.snd.fst u.snd.fst.fst.use
      u.snd.fst.snd.fst.use u.snd.snd.fst.fst.use u.snd.snd.fst.snd.use u.snd.fst.snd.snd.use
      u.fst.snd.snd.snd.use g

theorem program {g : Book} (f : ClosedBook g) : Calc size source (view g) := by
  have u := Calc.identity wire
  have out := compute u g
  have stamp : Ready size source now := u.snd.snd.snd.fst.use
  have prefix0 := out.fst.snd.fst.filter (fun i a => decide (a.1≤i.now)) (by
    intro w step ctx;exact step.fst.use.ratLe (stamp.pull Visit.i ctx))
  have avail := out.fst.fst.use.ratLe stamp
  have empty : Calc size source (fun i => (none : Option (Output (Site i.p.n)))) := PT.const u.input .tip
  apply (prefix0.pair (Calc.ifThen avail out.some empty)).same
  intro i
  rw [view,i.p.stable f (Refill.sees i.π i.now)]
  have h := (i.p.visit f (Refill.mask i.π i.now)).visit.1
  simp only [Call.shown,decide_eq_true_eq,h.visible]

theorem verified {g : Book} (f : ClosedBook g) : ∃ (vm : Machine) (q : Poly), ∀ p : Call,
    ∀ π : Site p.n → Rat, Served (geometry p.data) (sites p.n) p.group p.center p.waiting
      π p.first p.terminal 0 p.total p.clock p.credit p.basis (p.play g π) ∧
    ∀ time, let v : Snapshot := ⟨p,π,time⟩
      ∃ n, vm.Sends (pack v.source) n (pack (encode (view g v))) ∧
        n≤q.atN (pack v.source).length := by
  obtain ⟨vm,q,h⟩ := (program f).machine
  exact ⟨vm,q,fun p π => ⟨p.visit f π,fun t => h ⟨p,π,t⟩⟩⟩

end Snapshot
end OnlineRTSP.Listing
