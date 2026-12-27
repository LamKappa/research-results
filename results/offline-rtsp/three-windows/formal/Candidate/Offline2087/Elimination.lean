import Candidate.Offline2087.Widths
namespace Offline2087.Auxiliary
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Split

/-- Appendix B.1 without a supplied denominator. The point at which
the demand has been discharged is identified by p. -/
structure Elimination where
  n : Nat
  vs : List (Fin n)
  o : Fin n
  p : Fin n
  r : Fin n → Rat
  z : Cap (Fin n)
  requirements : Split.Valid vs o z r
  different : p≠o
  free : r p=0

namespace Elimination
def packIn (i : Elimination) :=
  (i.vs,i.o,i.p,Stored.save i.vs i.r,Stored.save (Network.complete i.vs) i.z)
def packOut (i : Elimination) :=
  recordCode i.vs (report i.vs i.o i.r i.p i.z (Network.complete i.vs))
def result (i : Elimination) := Stored.lookup (0:Rat) i.packOut.1

theorem exact_output (i : Elimination) :
    Split.Valid i.vs i.o i.result i.r ∧ Avoid i.p i.result ∧
    i.packOut.2=edits i.vs i.o i.r i.p i.z (Network.complete i.vs) ∧
    i.packOut.2.length=(Network.complete i.vs).length := by
  have k : i.result=eliminate i.vs i.o i.r i.p i.z := by
    funext e
    unfold result packOut
    rw [report_spec]
    exact Stored.saved _ (Stored.all_edges _ i.requirements.full e) _
  have t := eliminated i.requirements i.different i.free
  rw [k]
  unfold packOut;rw [report_spec]
  exact ⟨t.1,t.2,rfl,edit_size ..⟩

theorem code : Calc (size packIn) (bytes packIn) packOut := by
  have v := read packIn
  have pool : Pool (size packIn) (bytes packIn) (fun i => i.vs) :=
    ⟨v.fst,fun i => i.requirements.full⟩
  have nil : Calc (size packIn) (bytes packIn)
      (fun _ => ([] : Distribution.Table Unit)) := PT.const v.input .tip
  have zero := (v.code.const (0:Rat)).calc
  have rates : Apply (size packIn) (bytes packIn) (fun i => i.r) :=
    v.snd.snd.snd.fst.saved zero pool.full
  have cap : Apply (size packIn) (bytes packIn) (fun i => i.z) :=
    v.snd.snd.snd.snd.saved zero pool.graph.full
  have u := Split.Code.grid pool nil cap rates rates
  have w (i : Elimination) := grids i.requirements.full
    ([] : Distribution.Table Unit) i.r i.r i.z
  exact record_program pool v.snd.fst cap rates v.snd.snd.fst (fun i => i.requirements)
    (fun i => (w i).1) u.digits (fun i => (w i).2.2.2.2) (fun i => (w i).2.2.2.1)

theorem run :
    ∃ (m : Machine) (p : Poly), ∀ i : Elimination, ∃ t,
      m.Sends (pack (bytes packIn i)) t (pack (bytes packOut i)) ∧
      (pack (bytes packOut i)).length ≤ t ∧ t≤p.atN (bits i.packIn) ∧
      Split.Valid i.vs i.o i.result i.r ∧ Avoid i.p i.result ∧
      i.packOut.2=edits i.vs i.o i.r i.p i.z (Network.complete i.vs) ∧
      i.packOut.2.length=(Network.complete i.vs).length := by
  obtain ⟨m,p,k⟩ := digit_time (a:=packIn) (b:=packOut) (certified code)
  refine ⟨m,p,fun i => ?_⟩
  obtain ⟨t,a,b,d⟩ := k i
  exact ⟨t,a,b,d,i.exact_output⟩
end Elimination
end Offline2087.Auxiliary
