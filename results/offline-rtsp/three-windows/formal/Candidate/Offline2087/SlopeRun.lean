import Candidate.Offline2087.SlopeLive
import Candidate.Offline2087.SlopeProgress
import Candidate.Offline2087.QuotaProgram

namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network Growth Quota
variable {V : Type} [DecidableEq V]
def per (vs : List V) := vs.length+((Network.complete vs).length+vs.length)
def rounds (vs : List V) := 3*vs.length+1
def tests (vs : List V) := rounds vs * per vs

omit [DecidableEq V] in
theorem step_count (i : Growth.Instance V) (s : Growth.State V)
    (p : s.groups.length ≤ i.vs.length) :
    (comparisons i s).length ≤ per i.vs := by
  have w : (i.links s).length ≤ (Network.complete i.vs).length := by
    rw [Growth.Instance.links,List.length_map];exact List.length_filter_le ..
  have m : (i.stops s).length ≤ s.groups.length := by
    rw [Growth.Instance.stops,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (List.length_filter_le ..)
  rw [comparisons,List.length_append,burnList,List.length_map]
  have u := tournament_len (i.events s)
  unfold Growth.Instance.events at u ⊢
  rw [List.length_append] at u
  unfold per;omega

theorem nsteps {i : Growth.Instance V} (good : i.Input) (n : Nat) :
    (observed i n).2.length ≤ n * per i.vs := by
  induction n with
  | zero => simp [observed,Bit.repeatN]
  | succ n ih =>
    change ((observed i n).2++comparisons i (observed i n).1).length≤_
    rw [List.length_append,Nat.succ_mul]
    exact Nat.add_le_add ih (step_count _ _ (by rw [ordinary];exact (Growth.sizes good n).1))

def report (q : Request V) (j : Nat) : Reply :=
  let i := q.ordinary (sample q.mesh j)
  let w := observed i (rounds q.vs)
  (decide (q.promised≤prize q.vs q.scaled q.root w.1.read.out),w.2)

theorem ballot (q : Request V) (j : Nat) : (report q j).1=q.test j := by
  dsimp only [report]
  rw [ordinary];rfl

theorem traces {q : Request V} (l r : Nat) (p : l<r)
    (j : Nat) (m : j≤r-l) :
    Trace (alpha (r-l) j) (report q l).2 (report q r).2 (report q (l+j)).2 := by
  dsimp only [report]
  rw [sample_blend q.mesh_pos l r j p]
  exact (analytical (q.ordinary 0) (alpha_unit (by omega) j m)
    (sample q.mesh l) (sample q.mesh r) (rounds q.vs)).1

theorem decisions (q : Request V) (l r : Nat)
    (h : signs (report q l).2=signs (report q r).2) :
    (report q l).1=(report q r).1 := by
  let u := q.ordinary (sample q.mesh l)
  let v := q.ordinary (sample q.mesh r)
  have w := (analytical (q.ordinary 0) (t:=0) (by unfold unit;grind)
    (sample q.mesh l) (sample q.mesh r) (rounds q.vs)).2 h
  have x : (observed u (rounds q.vs)).1.bought=(observed v (rounds q.vs)).1.bought :=
    w.e₁.trans w.e₂.symm
  have y : (observed u (rounds q.vs)).1.asleep=(observed v (rounds q.vs)).1.asleep :=
    w.r₁.trans w.r₂.symm
  have eq : (observed u (rounds q.vs)).1.read=(observed v (rounds q.vs)).1.read := by
    unfold Growth.State.read
    rw [x,y]
  exact congrArg (fun t : Trial V => decide (q.promised≤prize q.vs q.scaled q.root t.out)) eq

theorem program {q : Request V} (h : q.Valid) (u : Perturbation q.d q.changed q.F q.D) :
    Program (report q) (tests q.vs) :=
  ⟨fun l r p j m => traces l r p j m,decisions q,fun j =>
    nsteps (h.accurate u j) (rounds q.vs)⟩

def endRange (q : Request V) := advance (report q) q.top (tests q.vs+1)
def indices (q : Request V) := ((endRange q).1.1,(endRange q).2.1)
def parameters (q : Request V) :=
  (sample q.mesh (indices q).1,sample q.mesh (indices q).2)

theorem bounds {q : Request V} (h : q.Valid) (u : Perturbation q.d q.changed q.F q.D)
    (pos : 0<q.target) :
    (indices q).1+1=(indices q).2 ∧ (indices q).2≤q.top ∧
    q.test (indices q).1=false ∧ q.test (indices q).2=true := by
  have p := (program h u).result (N:=q.top)
    ((ballot q _).trans (h.low u pos)) ((ballot q _).trans (h.high u))
  exact ⟨p.1,p.2.1,(ballot _ _).symm.trans p.2.2.1,(ballot _ _).symm.trans p.2.2.2⟩

theorem paired_runs {q : Request V} (h : q.Valid) (u : Perturbation q.d q.changed q.F q.D)
    (pos : 0<q.target) :
    let x := (q.ordinary (parameters q).1).run.read
    let y := (q.ordinary (parameters q).2).run.read
    ∃ lam l, Neighbor q.vs q.root q.scaled x y l q.changed lam ∧
      homeAmount q.root (history l) ≤ 2*q.D ∧
      (∀ e, Quota.load (history l) e ≤ q.changed e) ∧
      prize q.vs q.scaled q.root x.out < q.promised ∧ q.promised ≤ prize q.vs q.scaled q.root y.out := by
  obtain ⟨a,_,low,high⟩ := bounds h u pos
  have k := sample_gap q.small_spacing (indices q).1
  rw [a] at k
  obtain ⟨lam,l,z,c,p⟩ := adjacent_runs (b:=q.scene h)
    (α:=(parameters q).1) (γ:=(parameters q).2)
    (h.ready u) (increasing u) u.diameter (sample_positive q.mesh_pos _) k.1
    (sample_generic q.span_le _) (sample_generic q.span_le _)
    (fun _ _ s t => at_most_one k.2 s t)
  have r : ¬q.promised ≤ prize q.vs q.scaled q.root (q.ordinary (parameters q).1).run.read.out :=
    of_decide_eq_false low
  refine ⟨lam,l,z,c,p,?_,of_decide_eq_true high⟩
  change prize q.vs q.scaled q.root (q.ordinary (parameters q).1).run.read.out < q.promised
  grind
end Offline2087.Parametric
