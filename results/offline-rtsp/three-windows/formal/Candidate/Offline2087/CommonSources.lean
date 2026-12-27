import Candidate.Offline2087.SplitProgram
import Candidate.Offline2087.CombineArc
namespace Offline2087.Auxiliary
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Split Distribution

/-! Appendix B before merging a nonempty set of common sources.
Unit arcs between these sources are for the cut test only. Every new
physical arc satisfies the original capacity. -/
structure Many where
  n : Nat
  vs : List (Fin n)
  o : Fin n
  others : List (Fin n)
  starting : Table (Tag n)
  targets : Fin n → Rat
  flow : Edge (Fin n) → Rat
  full : ∀ v, v∈vs
  clean : vs.Nodup
  live : normalized starting
  prior : ∀ a∈starting, ∀ v∈o::others, tagged n a.1 v=true
  target : ∀ v, 0≤targets v ∧ targets v≤1
  nn : ∀ e, 0≤flow e
  balance : Split.balanced vs flow
  incoming : ∀ S : Quota.Side (Fin n), (∀ v∈o::others, S v=false) → ∀ v, S v=true →
    max 0 (targets v-Split.source (tagged n) starting v) ≤ cut vs flow (Split.flip S)

namespace Many
variable (x : Many)
def roots := x.o::x.others
def capacity (e : Edge (Fin x.n)) := x.flow e + Channel.bridge x.roots e

theorem cutting (S : Quota.Side (Fin x.n)) :
    cut x.vs x.capacity S=cut x.vs x.flow S+cut x.vs (Channel.bridge x.roots) S := by
  unfold cut
  rw [←sumOn_add]
  apply sumOn_congr
  intro e _
  unfold Split.emit capacity
  split <;> grind

theorem ready : Premises x.vs x.o (tagged x.n) x.starting x.targets x.capacity := by
  have nn (e) : 0≤x.capacity e := Rat.add_nonneg (x.nn e) (Channel.bridge_nn _ _)
  have symm : Channel.symmetric (Channel.bridge x.roots) := by
    intro e
    unfold Channel.bridge Channel.rev
    dsimp only;grind
  refine ⟨x.full,x.clean,x.live,fun a h => x.prior a h x.o (.head _),x.target,nn,?_,?_⟩
  · intro S
    rw [cutting,cutting,x.balance S,Channel.balanced symm x.vs S]
  · intro S o v t
    by_cases u : ∀ w∈x.roots, S w=false
    · have b := x.incoming S u v t
      rw [cutting]
      have := cut_nn (Channel.bridge_nn x.roots) x.vs (Split.flip S)
      grind
    · obtain ⟨w,b⟩ := Classical.not_forall.mp u
      have m : w∈x.roots := Classical.byContradiction (fun k => b (fun h => False.elim (k h)))
      have a : S w=true := by have := fun p => b (fun _ => p);grind
      have z := arc_le nn x.full (S:=Split.flip S) (a:=x.o) (b:=w)
        (by simp [Split.flip,o]) (by simp [Split.flip,a])
      have one : Channel.bridge x.roots (x.o,w)=1 := ite_eq_left ⟨.head _,m⟩
      rw [capacity,one] at z
      have lo : 0≤Split.source (tagged x.n) x.starting v := mass_nn x.live.1 _
      have := x.nn (x.o,w);have := x.target v;grind

def packOut := Split.expansion x.vs x.o (tagged x.n) x.starting x.targets x.capacity
def packIn := (x.vs,x.others,x.starting,Stored.save x.vs x.targets,
    Stored.save (Network.complete x.vs) x.flow,x.o)

theorem original (e : Edge (Fin x.n)) : used x.packOut e≤x.flow e := by
  obtain ⟨_,_,_,_,p,t⟩ := x.ready.extension
  by_cases r : e.2∈x.roots
  · have absent (a) (m : a∈x.packOut) : e∉a.1.2 := by
      obtain ⟨⟨u,k,l⟩,_,endpt⟩ := t a m
      have v := x.prior _ k e.2 r
      intro h
      have y := endpt _ h
      rw [l,v] at y;contradiction
    have zero : used x.packOut e=0 := by
      apply Eq.trans _ (all_zero x.packOut)
      apply sumOn_congr
      intro a m
      exact ite_eq_right (fun h => absent a m (of_decide_eq_true h))
    rw [zero];exact x.nn e
  · have z : used x.packOut e≤x.capacity e := p e
    simpa only [capacity,Channel.bridge,r,and_false,ite_false,Rat.add_zero] using z

theorem code : Calc (size packIn) (bytes packIn) packOut := by
  have r := read packIn
  have k : Pool (size packIn) (bytes packIn) (fun i => i.vs) :=
    ⟨r.fst,fun i => i.full⟩
  have v := (r.code.const (0:Rat)).calc
  have src : RootProgram (size packIn) (bytes packIn)
      (fun i => Tag i.n) (fun i => Fin i.n) (fun i => tagged i.n) := by
    intro J y f a ctx h
    exact (h.snd.member h.fst.snd).calc
  have cap : Apply (size packIn) (bytes packIn) (fun i => i.flow) :=
    r.snd.snd.snd.snd.fst.saved v k.graph.full
  have aug : Apply (size packIn) (bytes packIn) (fun i => i.capacity) := by
    intro J y f e ctx q
    have a := (r.snd.snd.snd.snd.snd.cons r.snd.fst).pull f ctx
    have b := (q.fst.member a).and (q.snd.member a)
    apply (((cap.pull f ctx).atArg q).use.ratAdd
      (b.ite (ctx.const (1:Rat)) (ctx.const 0))).calc.same
    intro i
    simp only [capacity,Channel.bridge,roots,packIn,Bool.and_eq_true]
    grind
  exact Split.Code.expansion k r.snd.snd.snd.snd.snd src r.snd.snd.fst
    aug (r.snd.snd.snd.fst.saved v k.full) (fun i => i.ready)

theorem extension :
    ∃ (vm : Machine) (p : Poly), ∀ i : Many, ∃ t,
      vm.Sends (pack (bytes packIn i)) t (pack (bytes packOut i)) ∧
      t≤p.atN (pack (bytes packIn i)).length ∧
      let W := i.packOut
      normalized W ∧ W.length≤i.starting.length+overhead i.vs ∧
      (∀ test, Distribution.mass (old W) test = Distribution.mass i.starting test) ∧
      (∀ v, i.targets v≤covered (tagged i.n) W v) ∧
      (∀ e, used W e≤i.flow e) ∧
      ∀ w∈W, (∃ u∈i.starting, w.1.1=u.1) ∧ Branch (tagged i.n w.1.1) w.1.2 ∧
        ∀ e∈w.1.2, tagged i.n w.1.1 e.2=false := by
  obtain ⟨m,p,k⟩ := certified code
  refine ⟨m,p,?_⟩;intro i
  obtain ⟨t,b,d⟩ := k i
  obtain ⟨v,a,f,g,_,l⟩ := i.ready.extension
  exact ⟨t,b,d,v,a,f,g,i.original,l⟩
end Many
end Offline2087.Auxiliary
