import Candidate.ScaledGeometry
import Candidate.ReadStage
import Candidate.TimedRuns
namespace OnlineRTSP.Bit
open Stack hiding Code
open Network Geo Dilation
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type} [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)]
    [fv : ∀ i, Faithful (V i)] {pool : ∀ i, List (V i)}
    {se : ∀ i, List (Ball (V i))} {a : ∀ i, Stage (V i)}
    {d d' : ∀ i, Space (V i)} {o : ∀ i, V i} {p0 : ∀ i, Ball (V i)}
    {k u : I → Rat} {π : ∀ i, V i → Rat} {path : ∀ i, Drive.Script (V i)}

omit dv fv in
theorem Calc.magnify (val : Calc N s p0) (m : Ready N s k) :
    Calc N s (fun i => expand (k i) (p0 i)) :=
  val.fst.pair (m.ratMul val.snd.use).calc

omit dv fv in
theorem Ground.grow_by (h : Ground N s d pool se) (m : Ready N s k)
    (fac : ∀ i, Factor (k i) (d i) (d' i)) :
    Ground N s d' pool (fun i => (se i).map (expand (k i))) := by
  refine ⟨h.vertices,?_,?_,fun i => basis_map (fac i).positive (h.base i)⟩
  · intro J z f l ctx e
    exact ((m.pull f ctx).ratMul (h.metric f l ctx e).use).calc.same
      (fun j => ((fac (f j)).edge ..).symm)
  · exact h.seeds.map _ (fun x ctx => x.magnify (m.pull Visit.i ctx))

omit dv fv in
theorem Scan.zoom (q : Scan N s se a) (m : Ready N s k) (pos : ∀ i,0<k i) :
    Scan N s (fun i => (se i).map (expand (k i))) (fun i => Dilation.shift (k i) (a i)) := by
  have rad := (Calc.snd q).fst.map (fun i v => (expand (k i) v.1,k i*v.2)) (by
    intro z v ctx
    have r := m.pull Visit.i ctx
    exact (v.fst.magnify r).pair (r.ratMul v.snd.use).calc)
  have reps := (Calc.snd q).snd.map (fun i v => (expand (k i) v.1,expand (k i) v.2)) (by
    intro z v ctx
    have r := m.pull Visit.i ctx
    exact (v.fst.magnify r).pair (v.snd.magnify r))
  apply (q.time.calc.pair (rad.pair reps)).same
  intro i
  simp only [frame,Stored.save,List.map_map,Function.comp_def,raised (pos i),Dilation.shifted (pos i)]
  rfl

end OnlineRTSP.Bit

