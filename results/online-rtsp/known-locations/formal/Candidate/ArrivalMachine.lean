import Candidate.ReturnBits
namespace OnlineRTSP.Bit
open Stack Network Deterministic
structure Arrival (J : Nat) where
  n : Nat
  data : Data n
  se : List (Geo.Ball (Site n))
  fine : Geo.Stage (Site n)
  coarse : Geo.Stage (Site n)
  line : List (Site n)
  done : List (Site n)
  left : Site n → List (Site n)
  cell : Cell
  r : Calendar n
  time : Rat
  geometryOk : Geo.Geometry (geometry data) (sites n) none se fine coarse (2*Geo.sparseFactor J)
  inventory : Geo.Outstanding (geometry data) (sites n) se coarse none done left
  unit : Geo.totalPrice (geometry data) (sites n) se coarse=1

namespace Arrival
variable {J : Nat}

def wire (p : Arrival J) :=
  (((List.replicate p.n (),distances p.data),(p.se,frame p.se p.fine,frame p.se p.coarse)),
    ((p.line,p.done,Stored.save (sites p.n) p.left),(settings p.cell,p.time,
      Stored.save (sites p.n) (fun x => decide (p.time<Geo.reveal p.r x)))))

def result (p : Arrival J) :=
  Geo.arrivalPlan (geometry p.data) (sites p.n) p.se p.fine p.coarse none p.done p.line
    p.left p.cell (Geo.reveal p.r) p.time J

def due (p : Arrival J) :=
  Geo.timedLaunch (geometry p.data) (sites p.n) p.se p.coarse none p.done p.line J p.left p.cell p.time

def groups (p : Arrival J) :=
  Geo.reportAt (geometry p.data) (sites p.n) p.se p.coarse none p.done p.left

def size (p : Arrival J) := width p.wire
def source (p : Arrival J) := encode p.wire

theorem run_from {N : Arrival J → Nat} {Z : Arrival J → Expr}
    (u : Calc N Z wire) : Calc N Z result := by
  have dim : Unary N Z n := u.fst.fst.fst.use
  have metric := dim.fares (d:=data) u.fst.fst.snd.use
  have h : Ground N Z (fun p => geometry p.data) (fun p => sites p.n) se :=
    ⟨dim.pool,metric,u.fst.snd.fst,fun p => p.geometryOk.assembly.data⟩
  have a : Scan N Z se fine := u.fst.snd.snd.fst
  have b : Scan N Z se coarse := u.fst.snd.snd.snd
  have root : Calc N Z (fun p => (none : Site p.n)) := PT.const u.input .tip
  have no : Calc N Z (fun p => ([] : List (Site p.n))) := PT.const u.input .tip
  have old := h.vertices.lookup (f:=left) u.snd.fst.snd.snd no
  have mask := h.vertices.lookup (f:=fun p x => decide (p.time<Geo.reveal p.r x))
    u.snd.snd.snd.snd (u.code.const false).calc
  have visited : Calc N Z done := u.snd.fst.snd.fst
  have road : Calc N Z line := u.snd.fst.fst
  have params : Ready N Z (fun p => settings p.cell) := u.snd.snd.fst.use
  have now : Ready N Z time := u.snd.snd.snd.fst.use
  unfold result
  exact Ground.arrivalPlan (I:=Arrival J) (n:=N) (s:=Z) (V:=fun p => Site p.n)
    (pool:=fun p => sites p.n) (se:=se) (d:=fun p => geometry p.data)
    (lower:=fine) (upper:=coarse) (o:=fun _ => none) (done:=done) (line:=line)
    (c:=cell) (r:=fun p => Geo.reveal p.r) (time:=time) (left:=left)
    h a b root visited road params now mask old J geometryOk inventory unit

theorem code (J : Nat) : Calc (size (J:=J)) source result :=
  run_from (J:=J) (Calc.identity (wire (J:=J)))

def Conditions (p : Arrival J) :=
  let d := geometry p.data
  let C := OPT p.data p.r
  let g := Geo.outward d p.se p.coarse none (Geo.timetable p.data p.r)
  Geo.Returned d (sites p.n) p.se p.coarse none p.done p.line p.left p.cell p.time ∧
  0 ≤ p.time ∧ (∃ v ∈ sites p.n, p.time<Geo.reveal p.r v) ∧
  (∀ x ∈ p.done, Geo.reveal p.r x ≤ p.time) ∧
  FirstTour p.due (Geo.delta C p.due.x) (Geo.errorLimit C) (Geo.overrun g p.due.x)

def Guarantee (p : Arrival J) :=
  let d := geometry p.data
  let u := p.groups
  let A := p.due
  let X := Geo.activePoints d (sites p.n) p.se p.coarse none p.done
  Bounds u ∧ A.Legal ∧ A.masses=vectorize u u.mu ∧ A.remain=vectorize u u.residual ∧
  A.work=Geo.oldSum d p.se p.coarse none p.left ∧ Geo.Near d X none p.result.1 ∧
  A.length=via d none none p.result.1 ∧ 0 ≤ A.length ∧ A.length ≤ A.x ∧
  Geo.Supported d (sites p.n) p.se p.fine p.coarse none p.done A (Geo.reveal p.r) p.time p.left
    (OPT p.data p.r) (2*Geo.sparseFactor J) (Geo.scale_nonnegative J)

theorem sound (p : Arrival J) (m : p.Conditions) : p.Guarantee := by
  obtain ⟨f,pos,pending,fin,first⟩ := m
  obtain ⟨ok,_,a,b,c,d,r,s,t⟩ := f.good p.geometryOk all_sites
  have price := f.early p.geometryOk all_sites (Geo.dated_opt p.data p.r) pos pending fin first
  exact ⟨s,ok,c,d,r,t,rfl,a,b,price⟩

theorem verified (J : Nat) :
    ∃ (vm : Machine) (q : Poly), ∀ p : Arrival J,
      (∃ k, vm.Sends (pack p.source) k (pack (encode p.result)) ∧ k ≤ q.atN (pack p.source).length) ∧
      (p.Conditions → p.Guarantee) := by
  obtain ⟨vm,q,h⟩ := (code J).machine
  exact ⟨vm,q,fun p => ⟨h p,sound p⟩⟩

end Arrival
end OnlineRTSP.Bit
