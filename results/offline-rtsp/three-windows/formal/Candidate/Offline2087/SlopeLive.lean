import Candidate.Offline2087.SlopeLine
import Candidate.Offline2087.Progress
namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network Growth Quota
variable {V : Type} {t x y : Rat} {a b c : Growth.State V}

theorem tally_step (f : Side V → Bool) (i : Growth.Instance V) (a : Growth.State V) :
    tally f (i.step a) =
      i.dt a*sumOn (i.active a) (fun S => if f S then 1 else 0) + tally f a := by
  rw [tally,Growth.Instance.step_dual,sum_append]
  apply congrArg (·+tally f a)
  simp only [Growth.Instance.piece,Segment.lots,sum_map,←sum_left]
  exact sumOn_congr _ (fun v _ => by split <;> grind)

theorem stepping {i j : Growth.Instance V} (g : a.groups=b.groups)
    (e : a.bought=b.bought) (r : a.asleep=b.asleep) (p : i.inactive a=j.inactive b)
    (h : (i.winner a).1=(j.winner b).1) :
    (i.step a).groups=(j.step b).groups ∧
    (i.step a).bought=(j.step b).bought ∧ (i.step a).asleep=(j.step b).asleep := by
  unfold Growth.Instance.step;dsimp only
  rw [h,g,e,p,r]
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem Live.move {i j k : Growth.Instance V} (v : Live t a b c)
    (w : Together i j k a b c) (f : paired t (i.winner a) (j.winner b) (k.winner c)) :
    Live t (i.step a) (j.step b) (k.step c) := by
  obtain ⟨ga,ea,ra⟩ := stepping v.g₁ v.e₁ v.r₁ w.p f.1
  obtain ⟨gb,eb,rb⟩ := stepping v.g₂ v.e₂ v.r₂ w.q f.2.1
  refine ⟨ga,gb,ea,eb,ra,rb,fun g => ?_⟩
  have dt : k.dt c=blend t (i.dt a) (j.dt b) := f.2.2
  rw [tally_step,tally_step,tally_step,w.f,w.g,dt,v.totals,blend_scale,blend_plus]

theorem Live.combine (h : unit t) (v : Live t a b c) (i : Growth.Instance V) (x y : Rat) :
    let A := vary i x
    let B := vary i y
    let C := vary i (blend t x y)
    Trace t (comparisons A a) (comparisons B b) (comparisons C c) ∧
      (signs (comparisons A a)=signs (comparisons B b) →
        Live t (A.step a) (B.step b) (C.step c)) := by
  have fl := v.flags i x y
  constructor
  · exact fl.append (fun p => (elected h (v.options i (v.same_sets i h p))).1)
  · intro e
    obtain ⟨u,d⟩ := fl.split e
    have w := v.same_sets i h u
    exact v.move w ((elected h (v.options i w)).2 d)

abbrev Measured (V : Type) := Growth.State V × List Rat
def logStep (i : Growth.Instance V) (w : Measured V) :=
  (i.step w.1,w.2 ++ comparisons i w.1)
variable [DecidableEq V]
def observed (i : Growth.Instance V) (n : Nat) : Measured V :=
  Bit.repeatN (logStep i) (Growth.empty i.vs,[]) n

theorem ordinary (i : Growth.Instance V) (n : Nat) :
    (observed i n).1=Bit.repeatN i.step (Growth.empty i.vs) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change i.step (observed i n).1=i.step _
    rw [ih]

theorem analytical (q : Growth.Instance V) (u : unit t) (x y : Rat) (n : Nat) :
    let A := observed (vary q x) n
    let B := observed (vary q y) n
    let C := observed (vary q (blend t x y)) n
    Trace t A.2 B.2 C.2 ∧ (signs A.2=signs B.2 → Live t A.1 B.1 C.1) := by
  induction n with
  | zero =>
    exact ⟨.empty,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => (blend_fixed _ 0).symm⟩⟩
  | succ n ih =>
    dsimp only at ih
    obtain ⟨a,b⟩ := ih
    have h (e) := (b e).combine u q x y
    refine ⟨a.append (fun p => (h p).1),fun k => ?_⟩
    have z := a.split k
    exact (h z.1).2 z.2
end Offline2087.Parametric
