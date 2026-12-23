import Candidate.CloseRoutine
namespace OnlineRTSP.Listing
open Network Enclose Bit Stack
structure EndCall (J : Nat) where
  p : StartTail J
  π : Site p.n → Rat
  now : Rat

namespace EndCall
variable {J : Nat} {g : Book}

def wire (v : EndCall J) :=
  (((List.replicate v.p.n (),distances v.p.data),(v.p.origin,v.p.visits,v.p.options)),
    ((v.p.time,v.p.budget),v.now,
      Stored.save (sites v.p.n) (fun x => if v.π x≤v.now then some (v.π x) else none)))

def size (v : EndCall J) := Bit.width v.wire
def source (v : EndCall J) := encode v.wire
def snapshot (g : Book) (v : EndCall J) := Drive.throughTime v.now (v.p.complete g v.π).2

theorem evaluate {N : EndCall J → Nat} {Z : EndCall J → Expr} (u : Calc N Z wire)
    (f : ClosedBook g) : Calc N Z (fun v => v.p.complete g (Refill.mask v.π v.now)) := by
  have dim : Unary N Z (fun v => v.p.n) := u.fst.fst.fst.use
  have matrix : Ready N Z (fun v => distances v.p.data) := u.fst.fst.snd.use.same (fun _ => rfl)
  have metric : Apply N Z (fun v => fare (geometry v.p.data)) :=
    Unary.fares (I:=EndCall J) (n:=N) (s:=Z) (m:=fun i => i.p.n) (d:=fun i => i.p.data) dim matrix
  have dates := dim.pool.lookup (f:=fun v x => if v.π x≤v.now then some (v.π x) else none)
    u.snd.snd.snd (u.code.const (none : Option Rat)).calc
  have stamp : Ready N Z now := u.snd.snd.fst.use
  have visible : Apply N Z (fun v => Refill.mask v.π v.now) := by
    intro A z p x ctx q
    have past := dates p x ctx q
    have later := (stamp.pull p ctx).ratAdd (ctx.const 1)
    exact (past.getD later.calc).same (fun _ => by dsimp only [Refill.mask];split <;> rfl)
  have visits : Calc N Z (fun v => v.p.visits) := u.fst.snd.snd.fst
  have arrival : Calc N Z (fun v => v.p.origin) := u.fst.snd.fst
  have home : Calc N Z (fun v => (none : Site v.p.n)) := PT.const u.input .tip
  have ride : Calc N Z (fun v => v.p.move g (Refill.mask v.π v.now)) :=
    Pool.stations (I:=EndCall J) (N:=N) (s:=Z) (V:=fun i => Site i.p.n)
      (pool:=fun i => sites i.p.n) (d:=fun i => geometry i.p.data)
      (π:=fun i => Refill.mask i.π i.now) (x0:=fun i => i.p.origin) (y0:=fun _ => none)
      (stops:=fun i => i.p.visits) (time:=fun i => i.p.time) (mode:=fun _ => false)
      (b:=fun i => i.p.budget) (H:=fun _ => 0) (parts:=fun i => i.p.parts)
      dim.pool metric visible visits arrival home u.snd.fst.fst.use (stamp.const false)
      u.snd.fst.snd.use (stamp.const 0) (fun i => i.p.arranged.ok) (fun i => i.p.allowed)
      (fun i => i.p.strict) f
  exact dim.pool.finalRun metric visible home visits ride u.fst.snd.snd.snd J

theorem program (f : ClosedBook g) :
    Calc (size (J:=J)) source (snapshot g) := by
  have u := Calc.identity (wire (J:=J))
  have v := evaluate u f
  have stamp : Ready (size (J:=J)) source now := u.snd.snd.fst.use
  apply (v.snd.filter (fun i a => decide (a.1≤i.now)) (by
    intro w step ctx;exact step.fst.use.ratLe (stamp.pull Visit.i ctx))).same
  intro i
  have eq := i.p.online f _ _ _ (Refill.sees i.π i.now)
  have ok := i.p.physical f (Refill.mask i.π i.now)
  exact (ok.visible _).trans eq.symm

theorem verified (J : Nat) (f : ClosedBook g) :
    ∃ (vm : Machine) (q : Poly), ∀ p : StartTail J,
      (∀ r : Calendar p.n, Geo.FinalCost (geometry p.data) none p.origin (Geo.reveal r)
        p.visits p.time (p.complete g (Geo.reveal r)) (p.estimate g r)) ∧
      Drive.Online (fun π => (p.complete g π).2) ∧
      ∀ (π : Site p.n → Rat) time, let a : EndCall J := ⟨p,π,time⟩
        ∃ n, vm.Sends (pack a.source) n (pack (encode (snapshot g a))) ∧
          n≤q.atN (pack a.source).length := by
  obtain ⟨vm,q,h⟩ := (program (J:=J) f).machine
  exact ⟨vm,q,fun p => ⟨p.actual f,p.online f,fun π time => h ⟨p,π,time⟩⟩⟩

end EndCall
end OnlineRTSP.Listing
