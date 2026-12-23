import Candidate.StageReader
namespace OnlineRTSP.Bit
open Network Stack Deterministic
variable {J : Nat} {I : Type} {n : I → Nat} {s : I → Expr}
    {P : I → StartCase J} {r : ∀ i, Calendar (P i).n}


theorem StartRead.branch (h : StartRead n s P r) :
    Calc n s (fun i => ((P i).segment (r i),(P i).nextOffer (r i))) := by
  apply Calc.byCase h.ready
  · have x := (h.trip.1.snd.fst.pre (fun z : {j // (P j).ready (r j)=false} => z.val)).pair
      ((h.offer.pre Subtype.val).some)
    exact x.same (fun j => by
      simp only [StartCase.segment,StartCase.nextOffer,j.property,Bool.false_eq_true,ite_false,List.append_nil])
  · have x := (h.trip.1.snd.fst.append h.close.snd).pre
      (fun z : {j // (P j).ready (r j)=true} => z.val)
    have output : Calc (fun z : {j // (P j).ready (r j)=true} => n z.val) (fun z => s z.val)
        (fun z => (P z.val).nextOffer (r z.val)) := by
      apply PT.same (PT.const x.input Expr.tip)
      intro z
      simp only [StartCase.nextOffer,z.property,ite_true];rfl
    exact (x.pair output).same (fun j => by simp only [StartCase.segment,j.property,ite_true])

theorem StartRead.output (h : StartRead n s P r) :
    Calc n s (fun i => (P i).output (r i)) := by
  have u := h.branch
  have left := h.ground.vertices.data.save h.trip.2
  exact u.fst.pair (h.trip.1.fst.pair (left.pair u.snd))

structure PrefixInput (J : Nat) where
  given : StartCase J
  calendar : Calendar given.n

namespace PrefixInput
variable {J : Nat}

def input (v : PrefixInput J) :=
  (((List.replicate v.given.n (),distances v.given.data),(v.given.se,frame v.given.se v.given.fine,frame v.given.se v.given.coarse)),
   ((v.given.line,settings v.given.cell,penalty v.given.cell.target),Stored.save (sites v.given.n) (Geo.reveal v.calendar)))

def size (v : PrefixInput J) := width v.input
def source (v : PrefixInput J) := encode v.input
def output (v : PrefixInput J) := v.given.output v.calendar

theorem extract {N : PrefixInput J → Nat} {Z : PrefixInput J → Expr} (u : Calc N Z input) :
    StartRead N Z given calendar := by
  have dim : Unary N Z (fun v => v.given.n) := u.fst.fst.fst.use
  have matrix : Ready N Z (fun v => distances v.given.data) :=
    u.fst.fst.snd.use.same (fun _ => rfl)
  have metric : Apply N Z (fun v => fare (geometry v.given.data)) :=
    Unary.fares (I:=PrefixInput J) (n:=N) (s:=Z) (m:=fun v => v.given.n) (d:=fun v => v.given.data) dim matrix
  have h : Ground N Z (fun v => geometry v.given.data) (fun v => sites v.given.n)
      (fun v => v.given.se) :=
    ⟨dim.pool,metric,u.fst.snd.fst,fun v => v.given.metric.assembly.data⟩
  have a : Scan N Z (fun v => v.given.se) (fun v => v.given.fine) := u.fst.snd.snd.fst
  have b : Scan N Z (fun v => v.given.se) (fun v => v.given.coarse) := u.fst.snd.snd.snd
  have line : Calc N Z (fun v => v.given.line) := u.snd.fst.fst
  have params : Ready N Z (fun v => settings v.given.cell) := u.snd.fst.snd.fst.use
  have price : Ready N Z (fun v => penalty v.given.cell.target) := u.snd.fst.snd.snd.use
  have dates := h.vertices.lookup (f:=fun v => Geo.reveal v.calendar) u.snd.snd (u.code.const (0:Rat)).calc
  exact StartRead.mk (J:=J) (I:=PrefixInput J) (n:=N) (s:=Z) (P:=given) (r:=calendar) h a b line params price dates

theorem supply (J : Nat) : StartRead (size (J:=J)) source given calendar :=
  extract (J:=J) (Calc.identity (input (J:=J)))

theorem code (J : Nat) : Calc (size (J:=J)) source output := (supply J).output

end PrefixInput
end OnlineRTSP.Bit
