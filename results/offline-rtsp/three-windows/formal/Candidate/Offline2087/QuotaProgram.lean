import Candidate.Offline2087.Given
import Candidate.Offline2087.PruneProgram

/-! A polynomial bit program for D1. Full finite enumeration of labels
and no duplicate labels are the only correctness facts used to bound
the running time. It need not recognize a valid cut relaxation. -/
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Growth Quota


def clockScene {V : Type} [DecidableEq V] (q : Request V) (nd : q.vs.Nodup) : Scene V where
  vs := q.vs
  root := q.root
  pay := q.paid
  test := ⟨q.edges,q.changed,q.K,q.U,q.U_pos,fun _ m => integral _ _ q.R_pos m,q.K_pos,
    independent (l:=q.edges) (simple_edges nd) q.X q.large⟩

theorem clockScene_ready {V : Type} [DecidableEq V] (q : Request V) (nd : q.vs.Nodup)
    (all : ∀ v, v ∈ q.vs) : (clockScene q nd).Ready := by
  refine ⟨all,nd,?_,rfl,Nat.le_refl _⟩
  intro e
  have pos : 0 < (q.U:Rat) := Rat.natCast_pos.mpr q.U_pos
  have a : 0 ≤ q.X e := q.d.pos ..
  have t : 0 ≤ column q.edges q.R e := Rat.natCast_nonneg
  have eq : (q.changed e-q.X e)*(q.U:Rat)=column q.edges q.R e :=
    perturbed_cost q.edges q.X q.R_pos e
  have h : 0 ≤ q.changed e-q.X e := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [eq,Rat.zero_mul];exact t
  change 0≤q.changed e
  grind

namespace Given
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {q : ∀ i, Request (V i)} {j : I → Nat}

theorem trial (h : Given n s V q) (k : Ready n s j) :
    Calc n s (fun i => ((q i).ordinary (Growth.sample (q i).mesh (j i))).run.read.out) := by
  letI : ∀ i, Indexed (V i) := fun i => ⟨(q i).vs,h.points.full i⟩
  let b := fun i => clockScene (q i) (h.distinct i)
  let time := fun i => Growth.sample (q i).mesh (j i)
  have input : Fixed n s V (fun i => (b i).atPrice (time i)) :=
    ⟨h.points,h.points.data,h.root,h.scaled,h.price,h.sample k⟩
  have valid (i) : (b i).Ready := clockScene_ready _ _ (h.points.full i)
  have pos (i) : 0≤time i := Rat.le_of_lt (sample_positive (q i).mesh_pos _)
  have gen (i) : ¬SmallPoint (b i).test.height (time i) :=
    sample_generic (q i).span_le _
  exact output (Program.run (b:=b) (a:=time) input h.K valid pos gen)

theorem vote (h : Given n s V q) : Apply n s (fun i => (q i).test) := by
  intro J y p j ctx a
  have u := h.pull p ctx
  have run := u.trial a.use
  have visited := u.root.cons (Program.vertices run)
  have earn := Program.gain u.points.data u.scaled visited
  exact (u.promised.ratLe earn).calc

theorem solver (h : Given n s V q) :
    Calc n s (fun i => (q i).order) := by
  have idx : Ready n s (fun i => (q i).split) := h.top.binaryMin h.vote
  have sub := Program.useTwo h.points h.metric h.scaled h.root h.promised
    (h.trial (idx.sub (idx.const 1))) (h.trial idx)
  have k := h.target.ratLe (idx.const 0)
  have nil : Calc n s (fun i => ([] : List (V i))) := PT.const k.input .tip
  exact (Calc.ifThen k nil (Calc.ifThen h.light sub h.points.data)).same
    (fun i => by simp only [Request.order,Request.low,Request.high,decide_eq_true_eq])

theorem quota_walk (h : Given n s V q) (input : ∀ i, (q i).Valid) :
    Calc n s (fun i => (q i).order) ∧
    ∀ i, let r := q i
         endpoint r.root (r.order++[r.root])=r.root ∧
         sumOn (Network.moves r.root (r.order++[r.root])) (Network.fare r.d) ≤
           2*Payment.price r.d r.F+14*r.D ∧
         quota r.vs r.p r.y ≤ Quota.gain r.vs r.p (r.root::r.order) :=
  ⟨h.solver,fun i => Request.D1 (input i)⟩
end Given
end Offline2087.Program
