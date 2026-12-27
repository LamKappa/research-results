import Candidate.Offline2087.SlopeChamber
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Growth Quota

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {q : ∀ i, Request (V i)}

omit fv in
theorem Given.leaves (h : Given n s V q)
    (w : Ready n s (fun i => Parametric.endRange (q i))) :
    Ready n s (fun i => (Parametric.parameters (q i),Parametric.knot (q i))) := by
  have a := h.sample w.fst.fst
  have b := h.sample w.snd.fst
  have p := Parametric.Code.pair_code w.fst.snd.snd w.snd.snd.snd
  have m : Ready n s (fun i => Parametric.marks (Parametric.endRange (q i))) :=
    ((p.calc.getD (w.const ((0:Rat),(0:Rat))).calc)).use
  exact (a.pair b).pair
    (((m.fst.ratMul b).ratSub (m.snd.ratMul a)).ratDiv (m.fst.ratSub m.snd))

theorem Given.locate (h : Given n s V q) :
    Ready n s (fun i => (Parametric.parameters (q i),Parametric.knot (q i))) := by
  apply Calc.use
  apply Parametric.Code.cached h.direct_search.calc
  intro y ctx v
  exact ((h.pull id ctx).leaves v.use).calc
end Offline2087.Program

namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Quota Growth Auxiliary
def result (i : Plain) := (parameters i.request,knot i.request)

/-- One deterministic bit machine prints both generic prices and their
exact critical point. On nontrivial instances the two stored outcomes
therefore give the actual limiting histories. -/
theorem direct_search :
    ∃ (vm : Machine) (p : Poly), ∀ i : Plain, ∃ steps,
      vm.Sends (pack (bytes Plain.packIn i)) steps (pack (bytes result i)) ∧
      (pack (bytes result i)).length≤steps ∧ steps≤p.atN (bits i.packIn) ∧
      let q := i.request
      let a := (result i).1.1
      let c := (result i).1.2
      let z := (result i).2
      let lower := (q.ordinary a).run.read
      let higher := (q.ordinary c).run.read
      (queries (report q) q.top (tests q.vs+1)).length≤2+2*(tests q.vs+1) ∧
      (0<q.target → q.illuminated=true →
        prize q.vs q.scaled q.root lower.out<q.promised ∧
        q.promised≤prize q.vs q.scaled q.root higher.out ∧
        Interior (q.scene i.valid) a c z ∧
        ∃ l, Neighbor q.vs q.root q.scaled lower higher l q.changed z ∧
          homeAmount q.root (history l)≤2*q.D ∧
          ∀ e, Quota.load (history l) e≤q.changed e) := by
  have source := Plain.supplied.locate
  obtain ⟨m,p,v⟩ := digit_time (a:=Plain.packIn) (b:=result) (certified source.calc)
  refine ⟨m,p,fun i => ?_⟩
  obtain ⟨t,r,s,w⟩ := v i
  refine ⟨t,r,s,w,total_calls ..,fun g d => ?_⟩
  have a := i.valid.positive d
  obtain ⟨l,h,k,u,f⟩ := exact_history i.valid a g
  obtain ⟨_,_,_,_,_,b,c⟩ := paired_runs i.valid a g
  exact ⟨b,c,f,l,h,k,u⟩
end Offline2087.Parametric
