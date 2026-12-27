import Candidate.Offline2087.TapeRun
import Candidate.Offline2087.QuotaProgram

/-! Standalone (D1). The input contains the metric table, arbitrary rational
rewards and coverages, an edge list with capacities, a root and a diameter
bound. No critical parameter or pair of trees is supplied to the algorithm. -/
namespace Offline2087.Auxiliary
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit
open Quota
structure Window where
  n : Nat
  q : Request (Fin n)
  valid : q.Valid

namespace Window
def packIn (x : Window) :=
  (x.q.vs,x.q.root,Stored.save (Network.complete x.q.vs) (fare x.q.d),
    Stored.save x.q.vs x.q.p,Stored.save x.q.vs x.q.y,x.q.F,x.q.D)
def packOut (x : Window) := x.q.root::(x.q.order++[x.q.root])

theorem supplied : Program.Given (Auxiliary.size packIn) (bytes packIn) (fun x => Fin x.n)
    (fun x => x.q) := by
  have x := read packIn
  have p := x.snd.snd
  have k : Pool (Auxiliary.size packIn) (bytes packIn) (fun x => x.q.vs) :=
    ⟨x.fst,fun x => x.valid.full⟩
  have z := (x.code.const (0:Rat)).calc
  exact ⟨k,fun x => x.valid.nodup,x.snd.fst,
    p.fst.saved z k.graph.full,p.snd.snd.snd.fst,
    p.snd.fst.saved z k.full,p.snd.snd.fst.saved z k.full,p.snd.snd.snd.snd.use⟩

theorem machine : Implements (bytes packIn) (bytes packOut) := by
  apply certified
  have d := supplied
  exact d.root.cons (d.solver.append d.root.singleton)

theorem D1 :
    ∃ (vm : Machine) (p : Poly), ∀ i : Window, ∃ t,
      vm.Sends (pack (bytes packIn i)) t (pack (bytes packOut i)) ∧
      t≤p.atN (pack (bytes packIn i)).length ∧
      let q := i.q
      endpoint q.root (q.order++[q.root])=q.root ∧
      sumOn (moves q.root (q.order++[q.root])) (fare q.d)≤2*Payment.price q.d q.F+14*q.D ∧
      quota q.vs q.p q.y≤gain q.vs q.p (q.root::q.order) := by
  obtain ⟨m,p,k⟩ := machine
  refine ⟨m,p,?_⟩;intro i
  obtain ⟨t,b,d⟩ := k i
  exact ⟨t,b,d,Request.D1 i.valid⟩

end Window
end Offline2087.Auxiliary
