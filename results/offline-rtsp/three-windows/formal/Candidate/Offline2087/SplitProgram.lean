import Candidate.Offline2087.TapeRun
import Candidate.Offline2087.AppendixB

namespace Offline2087.Auxiliary
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Split Distribution

/-- The first component is an opaque payload, for example a row identifier
followed by the old edge list. It is copied unchanged. -/
abbrev Tag (k : Nat) := Bits × List (Fin k)
def tagged (k : Nat) : Roots (Tag k) (Fin k) := fun a v => decide (v∈a.2)

structure Instance where
  n : Nat
  vs : List (Fin n)
  o : Fin n
  starting : Distribution.Table (Tag n)
  targets : Fin n → Rat
  flow : Edge (Fin n) → Rat
  support : Premises vs o (tagged n) starting targets flow

namespace Instance
def packIn (x : Instance) := (x.vs,x.o,x.starting,Stored.save x.vs x.targets,
  Stored.save (Network.complete x.vs) x.flow)
def packOut (x : Instance) := expansion x.vs x.o (tagged x.n) x.starting x.targets x.flow

theorem code : Calc (Auxiliary.size packIn) (bytes packIn) packOut := by
  have r := read packIn
  have k : Pool (Auxiliary.size packIn) (bytes packIn) (fun x => x.vs) :=
    ⟨r.fst,fun x => x.support.full⟩
  have v := (r.code.const (0:Rat)).calc
  have z : RootProgram (Auxiliary.size packIn) (bytes packIn)
      (fun x => Tag x.n) (fun x => Fin x.n) (fun x => tagged x.n) := by
    intro J y f x ctx h
    exact (h.snd.member h.fst.snd).calc
  exact Split.Code.expansion k r.snd.fst z r.snd.snd.fst
    (r.snd.snd.snd.snd.saved v k.graph.full) (r.snd.snd.snd.fst.saved v k.full)
    (fun x => x.support)
theorem machine : Implements (bytes packIn) (bytes packOut) := certified code

theorem extension :
    ∃ (vm : Machine) (p : Poly), ∀ i : Instance, ∃ t,
      vm.Sends (pack (bytes packIn i)) t (pack (bytes packOut i)) ∧
      t≤p.atN (pack (bytes packIn i)).length ∧
      let W := packOut i
      normalized W ∧ W.length≤i.starting.length+overhead i.vs ∧
      (∀ test, Distribution.mass (old W) test = Distribution.mass i.starting test) ∧
      (∀ v, i.targets v≤covered (tagged i.n) W v) ∧
      (∀ e, used W e≤i.flow e) ∧
      ∀ w∈W, (∃ u∈i.starting, w.1.1=u.1) ∧ Branch (tagged i.n w.1.1) w.1.2 ∧
        ∀ e∈w.1.2, tagged i.n w.1.1 e.2=false := by
  obtain ⟨m,p,k⟩ := machine
  refine ⟨m,p,?_⟩;intro i
  obtain ⟨t,b,d⟩ := k i
  exact ⟨t,b,d,i.support.extension⟩

end Instance
end Offline2087.Auxiliary
