import Candidate.Offline2087.SingleWindow

/-! Appendix D with the diameter removed from the header. All that is
encoded is the set of named vertices, the root, distances, point rewards,
required coverage and the given fractional edge weights. -/
namespace Offline2087.Auxiliary
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Quota
structure Plain where
  n : Nat
  vs : List (Fin n)
  root : Fin n
  d : Space (Fin n)
  p : Fin n → Rat
  y : Fin n → Rat
  edges : Payment.Fund (Fin n)
  full : ∀ v, v∈vs
  distinct : vs.Nodup
  reward : ∀ v∈vs, 0≤p v
  free : p root=0
  cuts : RootCuts vs root edges y

namespace Plain
def packIn (x : Plain) :=
  (x.vs,x.root,Stored.save (Network.complete x.vs) (fare x.d),
    Stored.save x.vs x.p,Stored.save x.vs x.y,x.edges)

def extreme (x : Plain) :=
  cheapest (fun e => -fare x.d e) (x.root,x.root) (Network.complete x.vs)
def D (x : Plain) := fare x.d x.extreme

theorem diam (x : Plain) : Diameter x.d x.D ∧ ∃ a b, x.d.d a b=x.D := by
  refine ⟨fun a b => ?_,x.extreme.1,x.extreme.2,rfl⟩
  have u := cheapest_le (z:=(a,b)) (fun e => -fare x.d e) (x.root,x.root) (Network.complete x.vs)
      (.tail _ (in_complete.mpr ⟨x.full a,x.full b⟩))
  change -x.D≤ -x.d.d a b at u
  grind

def request (x : Plain) : Request (Fin x.n) :=
  ⟨x.vs,x.root,x.d,x.p,x.y,x.edges,x.D⟩
def packOut (x : Plain) := x.root::(x.request.order++[x.root])

theorem valid (x : Plain) : x.request.Valid :=
  ⟨x.full,x.distinct,x.diam.1,x.reward,x.free,x.cuts⟩

theorem supplied : Program.Given (size packIn) (bytes packIn) (fun x => Fin x.n) request := by
  have x := read packIn
  have p := x.snd.snd
  have k : Pool (size packIn) (bytes packIn) (fun x => x.vs) := ⟨x.fst,fun i => i.full⟩
  have z := (x.code.const (0:Rat)).calc
  have f : Apply (size packIn) (bytes packIn) (fun x => fare x.d) := p.fst.saved z k.graph.full
  have a := k.graph.data.cheapest (x.snd.fst.pair x.snd.fst) (c:=fun x e => -fare x.d e)
    (fun ⦃_ _⦄ t _ ctx e => ((f.pull t ctx).atArg e).use.ratNeg.calc)
  exact ⟨k,fun x => x.distinct,x.snd.fst,f,p.snd.snd.snd,
    p.snd.fst.saved z k.full,p.snd.snd.fst.saved z k.full,(f.atArg a).use⟩

theorem D1 :
    ∃ (vm : Machine) (p : Poly), ∀ i : Plain, ∃ t,
      vm.Sends (pack (bytes packIn i)) t (pack (bytes packOut i)) ∧
      t≤p.atN (pack (bytes packIn i)).length ∧
      Diameter i.d i.D ∧ (∃ a b, i.d.d a b=i.D) ∧
      endpoint i.root (i.request.order++[i.root])=i.root ∧
      sumOn (moves i.root (i.request.order++[i.root])) (fare i.d)≤
        2*Payment.price i.d i.edges+14*i.D ∧
      quota i.vs i.p i.y ≤ gain i.vs i.p (i.root::i.request.order) := by
  have u : Calc (size packIn) (bytes packIn) packOut :=
    supplied.root.cons (supplied.solver.append supplied.root.singleton)
  obtain ⟨m,p,k⟩ := certified u
  refine ⟨m,p,?_⟩;intro i
  obtain ⟨t,b,d⟩ := k i
  exact ⟨t,b,d,i.diam.1,i.diam.2,Request.D1 i.valid⟩
end Plain
end Offline2087.Auxiliary
