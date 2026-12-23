import Candidate.PaymentBits
namespace OnlineRTSP.Refill
open Network Bit Stack

structure Scope where
  n : Nat
  data : Data n
  group : List (Site n)
  center : Site n
  waiting : List (Site n)
  kind : Bool
  first : Rat
  B : Rat
  H : Rat
  q : Rat
  a : Rat
  M : Rat
  tangent : Rat
  good : Standing (sites n) group waiting center
  admissible : OfferOK B q a M tangent

def Scope.plan (p : Scope) (r : Site p.n → Rat) :=
  follow (geometry p.data) (sites p.n) p.center p.waiting p.kind p.q p.a p.B p.H r p.first

def visible {V : Type} (t : Rat) (p : Payment V) :=
  (Drive.throughTime t p.1.1.2.1,if p.1.1.1 ≤ t then some p else none)

def notices (p : Scope) (r : Site p.n → Rat) (t : Rat) :=
  Stored.save (sites p.n) (fun x => if r x ≤ t then some (r x) else none)

def mask {V : Type} (r : V → Rat) (t : Rat) (x : V) := if r x ≤ t then r x else t+1

theorem sees {V : Type} (r : V → Rat) (t : Rat) : Drive.See r (mask r t) t := by
  intro x v e;rw [mask];split <;> grind

theorem certified (p : Scope) (r : Site p.n → Rat) :
    Recorded (geometry p.data) (sites p.n) p.group p.center p.waiting r p.first
      p.B p.H p.q p.a p.M p.tangent p.kind (p.plan r) :=
  payment p.good _ p.admissible .. 

theorem fixed_so_far (p : Scope) {r r' : Site p.n → Rat} {t : Rat} (u : Drive.See r r' t) :
    visible t (p.plan r)=visible t (p.plan r') := by
  have a : Agrees t (p.plan r) (p.plan r') :=
    account_known p.good _ p.admissible u p.first p.H p.kind
  by_cases back : (p.plan r).1.1.1 ≤ t
  · rw [a.2 back]
  · have no : ¬(p.plan r').1.1.1 ≤ t := by
      intro early
      have b : Agrees t (p.plan r') (p.plan r) :=
        account_known p.good _ p.admissible u.reverse p.first p.H p.kind
      rw [b.2 early] at early;contradiction
    simp only [visible,back,no,ite_false,a.1]

structure Input where
  p : Scope
  r : Site p.n → Rat
  t : Rat

namespace Input
def wire (v : Input) :=
  (((List.replicate v.p.n (),distances v.p.data),(v.p.center,v.p.waiting,v.p.kind)),
    ((v.p.first,v.p.B,v.p.H),(v.p.q,v.p.a),(v.t,notices v.p v.r v.t)))

def size (v : Input) := Bit.width v.wire
def source (v : Input) := encode v.wire

def response (v : Input) := visible v.t (v.p.plan v.r)

theorem execute {N : Input → Nat} {Z : Input → Expr} (u : Calc N Z wire) :
    Calc N Z (fun v => v.p.plan (mask v.r v.t)) := by
  have dim : Unary N Z (fun v => v.p.n) := u.fst.fst.fst.use
  have matrix : Ready N Z (fun v => distances v.p.data) :=
    u.fst.fst.snd.use.same (fun _ => rfl)
  have f : Apply N Z (fun v => fare (geometry v.p.data)) :=
    Unary.fares (I:=Input) (n:=N) (s:=Z) (m:=fun i => i.p.n) (d:=fun i => i.p.data) dim matrix
  have dates := dim.pool.lookup (f:=fun v x => if v.r x ≤ v.t then some (v.r x) else none)
    u.snd.snd.snd.snd (u.code.const (none : Option Rat)).calc
  have stamp : Ready N Z (fun v => v.t) := u.snd.snd.snd.fst.use
  have viewed : Apply N Z (fun v => mask v.r v.t) := by
    intro A z p x ctx q
    have past := dates p x ctx q
    have later := (stamp.pull p ctx).ratAdd (ctx.const 1)
    exact (past.getD later.calc).same (fun _ => by dsimp only [mask];split <;> rfl)
  have root : Calc N Z (fun i => i.p.center) := u.fst.snd.fst
  have jobs : Calc N Z (fun i => i.p.waiting) := u.fst.snd.snd.fst
  have now : Ready N Z (fun i => i.p.first) := u.snd.fst.fst.use
  have mode : Ready N Z (fun i => i.p.kind) := u.fst.snd.snd.snd.use
  have q : Ready N Z (fun i => i.p.q) := u.snd.snd.fst.fst.use
  have a : Ready N Z (fun i => i.p.a) := u.snd.snd.fst.snd.use
  have base : Ready N Z (fun i => i.p.B) := u.snd.fst.snd.fst.use
  have credit : Ready N Z (fun i => i.p.H) := u.snd.fst.snd.snd.use
  unfold Scope.plan
  exact Pool.follow (I:=Input) (n:=N) (s:=Z) (V:=fun i => Site i.p.n)
    (pool:=fun i => sites i.p.n) (d:=fun i => geometry i.p.data)
    (r:=fun i => mask i.r i.t) (o:=fun i => i.p.center) (left:=fun i => i.p.waiting)
    (time:=fun i => i.p.first) (kind:=fun i => i.p.kind) (q:=fun i => i.p.q)
    (alpha:=fun i => i.p.a) (B:=fun i => i.p.B) (H:=fun i => i.p.H)
    dim.pool f viewed root jobs now mode q a base credit

theorem extract {N : Input → Nat} {Z : Input → Expr} (u : Calc N Z wire) :
    Calc N Z response := by
  have out := execute u
  have now : Ready N Z Input.t := u.snd.snd.snd.fst.use
  have prefix0 := out.fst.fst.snd.fst.filter (fun i a => decide (a.1 ≤ i.t)) (by
    intro w step ctx
    exact step.fst.use.ratLe (now.pull Visit.i ctx))
  have avail := out.fst.fst.fst.use.ratLe now
  have none0 : Calc N Z (fun i => (none : Option (Payment (Site i.p.n)))) := PT.const u.input .tip
  apply (prefix0.pair (Calc.ifThen avail out.some none0)).same
  intro i
  rw [response,fixed_so_far i.p (sees i.r i.t)]
  have h := (certified i.p (mask i.r i.t)).real.1
  simp only [visible,decide_eq_true_eq,h.visible]

theorem code : Calc size source response := extract (Calc.identity wire)

theorem verified : ∃ (vm : Machine) (q : Poly), ∀ p : Scope, ∀ (r : Site p.n → Rat),
    Recorded (geometry p.data) (sites p.n) p.group p.center p.waiting r p.first
      p.B p.H p.q p.a p.M p.tangent p.kind (p.plan r) ∧
    ∀ t, let v : Input := ⟨p,r,t⟩
      ∃ steps, vm.Sends (pack v.source) steps (pack (encode (visible t (p.plan r)))) ∧
        steps ≤ q.atN (pack v.source).length := by
  obtain ⟨vm,q,h⟩ := code.machine
  exact ⟨vm,q,fun p r => ⟨certified p r,fun t => h ⟨p,r,t⟩⟩⟩

end Input
end OnlineRTSP.Refill
