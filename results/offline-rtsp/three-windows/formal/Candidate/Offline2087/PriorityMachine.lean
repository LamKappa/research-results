import Candidate.Offline2087.PriorityCode
import Candidate.Offline2087.TapeRun

namespace Offline2087.Priority
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit

structure Task where
  n : Nat
  request : Request (Fin n)
  valid : request.Valid

namespace Task

def packIn (x : Task) :=
  let q := x.request
  (q.vs,q.seed,Stored.save q.vs q.level,Stored.save q.vs q.need,
    Stored.save (Network.complete q.vs) q.c)
def packOut (x : Task) := x.request.answer

theorem code : Calc (Auxiliary.size packIn) (Auxiliary.bytes packIn) packOut := by
  have t := Auxiliary.read packIn
  have c : Pool (Auxiliary.size packIn) (Auxiliary.bytes packIn) (fun i => i.request.vs) :=
    ⟨t.fst,fun i => i.valid.full⟩
  have z := (t.code.const (0:Nat)).calc
  have k := t.snd.snd
  have d : Supplied (Auxiliary.size packIn) (Auxiliary.bytes packIn) (fun i => Fin i.n)
      (fun i => i.request) :=
    ⟨c,t.snd.fst,k.fst.saved z c.full,k.snd.fst.saved z c.full,
      k.snd.snd.saved (t.code.const (0:Rat)).calc c.graph.full,fun i => i.valid⟩
  exact d.answer

/-- All nonnegative rational directed costs. Waiting, static tour lengths
and comparison paths are absent from the input. Larger levels cover more
demands. The returned arc list, including its orientation, is charged. -/
theorem guarantee :
    ∃ (vm : Machine) (p : Poly), ∀ i : Task, ∃ t,
      vm.Sends (pack (Auxiliary.bytes packIn i)) t (pack (Auxiliary.bytes packOut i)) ∧
      t≤p.atN (pack (Auxiliary.bytes packIn i)).length ∧
      Forest i.request (packOut i) ∧
      ∀ L, i.request.Responsible L →
        sumOn (packOut i) i.request.c ≤ Request.price i.request.c L := by
  obtain ⟨m,p,k⟩ := Auxiliary.certified code
  refine ⟨m,p,?_⟩;intro i
  obtain ⟨t,x,y⟩ := k i
  exact ⟨t,x,y,i.valid.result⟩
end Task
end Offline2087.Priority
