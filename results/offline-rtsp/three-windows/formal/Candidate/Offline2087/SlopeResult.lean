import Candidate.Offline2087.SlopeJump
import Candidate.Offline2087.Elimination

namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Growth Quota Payment

variable {V : Type} [DecidableEq V] {q : Request V}
def solution (q : Request V) :=
  if q.target≤0 then []
  else if q.illuminated then
    useTwo q.vs q.d q.scaled q.root q.promised
      (q.ordinary (parameters q).1).run.read.out (q.ordinary (parameters q).2).run.read.out
  else q.vs

set_option maxHeartbeats 1300000 in
theorem earned (h : q.Valid) :
    Succeeds q.vs q.d q.p q.root q.target (2*price q.d q.F+14*q.D) (solution q) := by
  unfold solution
  split
  · next k =>
    exact ⟨Rat.le_trans k (gain_nn h.nonneg _),by rw [via_nil,q.d.diag];exact h.budget⟩
  · next k =>
    split
    · next m =>
      have z := h.positive m
      obtain ⟨lam,l,a,r,c,low,high⟩ := paired_runs h z (by grind)
      have eq := neighbors_suffice h.full a (fun _ _ => Rat.natCast_nonneg) h.cuts h.zero_root
        h.diameter (fun _ _ => c _) r (fun e => Rat.le_of_lt (z.strict e)) z.invoice low high
      obtain ⟨paid,amount⟩ := eq
      change q.promised ≤ gain q.vs q.scaled _ at paid
      rw [h.transfer,h.promised] at paid
      exact ⟨Rat.le_of_mul_le_mul_left paid q.gainScale_pos,amount⟩
    · next m =>
      have u : q.illuminated=false := by grind
      have all : gain q.vs q.p (q.root::q.vs)=sumOn q.vs q.p :=
        sumOn_congr q.vs (fun _ w => ite_eq_left (.tail _ w))
      exact ⟨by rw [all];exact h.all,by rw [Request.dark (h.lightness u)];exact h.budget⟩

end Offline2087.Parametric

namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Growth Quota
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {q : ∀ i, Request (V i)}
theorem Given.direct_search (h : Given n s V q) :
    Ready n s (fun i => Parametric.endRange (q i)) :=
  Parametric.Code.driver h.replies h.top h.testCount

theorem Given.direct_walk (h : Given n s V q) :
    Calc n s (fun i => Parametric.solution (q i)) := by
  apply Parametric.Code.cached h.direct_search.calc
  intro y ctx ans
  have g := h.pull id ctx
  have sub := Program.useTwo g.points g.metric g.scaled g.root g.promised
    (g.trial ans.fst.fst.use) (g.trial ans.snd.fst.use)
  have k := g.target.ratLe (ctx.const 0)
  have nil : Calc n y (fun i => ([] : List (V i))) := PT.const ctx.input .tip
  exact (Calc.ifThen k nil (Calc.ifThen g.light sub g.points.data)).same
    (fun i => by simp only [Parametric.solution,Parametric.parameters,Parametric.indices,
      decide_eq_true_eq,id_eq])
end Offline2087.Program

namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Auxiliary

def raw (x : Plain) := x.root::(solution x.request++[x.root])
theorem bit_search : Auxiliary.DigitsTime Plain.packIn (fun x => endRange x.request) :=
  Auxiliary.digit_time (Auxiliary.certified Plain.supplied.direct_search.calc)

set_option maxHeartbeats 1300000 in
theorem direct_window :
    ∃ (vm : Machine) (p : Poly), ∀ i : Plain, ∃ t,
      vm.Sends (pack (bytes Plain.packIn i)) t (pack (bytes raw i)) ∧
      (pack (bytes raw i)).length≤t ∧ t≤p.atN (bits i.packIn) ∧
      endpoint i.root (solution i.request++[i.root])=i.root ∧
      sumOn (moves i.root (solution i.request++[i.root])) (fare i.d)≤
        2*Payment.price i.d i.edges+14*i.D ∧
      quota i.vs i.p i.y ≤ gain i.vs i.p (i.root::solution i.request) := by
  have e := Plain.supplied
  have s : Calc (size Plain.packIn) (bytes Plain.packIn) raw :=
    e.root.cons (e.direct_walk.append e.root.singleton)
  obtain ⟨m,p,v⟩ := digit_time (a:=Plain.packIn) (b:=raw) (certified s)
  refine ⟨m,p,fun i => ?_⟩
  obtain ⟨k,b,d,u⟩ := v i
  exact ⟨k,b,d,u,closes (earned i.valid)⟩
end Offline2087.Parametric
