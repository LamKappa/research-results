import Candidate.Offline2087.SlopeWidth
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Growth Quota

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {b : ∀ i, Scene (V i)} {a : I → Rat} {j : I → Nat} {q : ∀ i, Request (V i)}

section
variable [cvx : ∀ i, Indexed (V i)]
theorem Fixed.comparisons {i : ∀ x, Growth.Instance (V x)} (f : Fixed n s V i) :
    Apply n s (fun k => Parametric.comparisons (i k)) := by
  intro J y p u ctx state
  have v := f.pull p ctx
  have data : Calc (fun x => n (p x)) y (fun x => Parametric.burnList (i (p x)) (u x)) := by
    apply (fields state).fst.map
    intro z w c
    exact ((v.pull Visit.i c).bank (state.pull Visit.i c) w).calc
  exact data.append (Parametric.Code.tour ((v.links state).append (v.stops state)))

theorem announced (data : Fixed n s V (fun i => (b i).atPrice (a i)))
    (coeff : Ready n s (fun i => (b i).test.B)) (valid : ∀ i, (b i).Ready)
    (pos : ∀ i, 0 ≤ a i) (gen : ∀ i, ¬ SmallPoint (b i).test.height (a i)) :
    Calc n s (fun i => Parametric.observed ((b i).atPrice (a i)) (b i).steps) := by
  have list : Calc n s (fun i => (b i).vs) := data.vertices
  have l : Calc n s (fun i => (b i).test.l) :=
    list.graph.same (fun i => (valid i).catalogue.symm)
  have time : Ready n s a := data.atTime
  have fees : Calc n s (fun i => ((b i).test.l.map (b i).test.c)) := l.vector data.prices
  have fuel : Unary n s (fun i => (b i).steps) :=
    (Unary.times (u:=fun _ => 3) (time.const [(),(),()]) list.asDisplay.num).plus
      (v:=fun _ => 1) (time.const [()])
  have r : Bounded n (fun i => room (b i) (a i)) :=
    cap_poly data.pool.bound list.asDisplay.num.bound fuel.bound
      (width_poly l.asDisplay.num.bound fuel.bound coeff.digits time.ratBound fees.bound)
  have nilG : Calc n s (fun i => ([] : Graph (V i))) := PT.const list.input .tip
  have nilT : Calc n s (fun i => ([] : List (Lot (V i)))) := PT.const list.input .tip
  have nilP : Calc n s (fun i => ([] : Parts (V i))) := PT.const list.input .tip
  have init : Calc n s (fun i => Growth.empty (b i).vs) :=
    (start data.pool list).pair (nilG.pair (nilT.pair nilP))
  apply Parametric.Code.sequence_cost (g:=fun i => ((b i).atPrice (a i)).step)
    (trace:=fun i => Parametric.comparisons ((b i).atPrice (a i))) fuel init
    _ data.comparisons r (fun i k h => stored (valid i) (pos i) (gen i) k h)
  intro J y p x ctx state
  exact (data.pull p ctx).advance state
end

theorem Given.report (h : Given n s V q) (k : Ready n s j) :
    Calc n s (fun i => Parametric.report (q i) (j i)) := by
  letI : ∀ i, Indexed (V i) := fun i => ⟨(q i).vs,h.points.full i⟩
  let b := fun i => clockScene (q i) (h.distinct i)
  let time := fun i => Growth.sample (q i).mesh (j i)
  have input : Fixed n s V (fun i => (b i).atPrice (time i)) :=
    ⟨h.points,h.points.data,h.root,h.scaled,h.price,h.sample k⟩
  have valid (i) : (b i).Ready := clockScene_ready _ _ (h.points.full i)
  have pos (i) : 0 ≤ time i := Rat.le_of_lt (sample_positive (q i).mesh_pos _)
  have gen (i) : ¬SmallPoint (b i).test.height (time i) :=
    sample_generic (q i).span_le _
  have z := announced (b:=b) (a:=time) input h.K valid pos gen
  apply Parametric.Code.cached z
  intro x ctx u
  have d := h.pull id ctx
  have visited := d.root.cons (Program.vertices (output u.fst))
  have earn := Program.gain d.points.data d.scaled visited
  exact (d.promised.ratLe earn).calc.pair u.snd

theorem Given.replies (h : Given n s V q) :
    Apply n s (fun i => Parametric.report (q i)) :=
  fun ⦃_ _⦄ k _ ctx x => (h.pull k ctx).report x.use

omit dv fv in
theorem Given.testCount (h : Given n s V q) :
    Unary n s (fun i => Parametric.tests (q i).vs + 1) := by
  have v := h.points.data.asDisplay.num
  have p := v.plus (h.points.graph.data.asDisplay.num.plus v)
  have a := (Unary.times (u:=fun _ => 3) (h.root.code.const [(),(),()]) v).plus
    (v:=fun _ => 1) (h.root.code.const [()])
  exact (a.times p).plus (v:=fun _ => 1) (h.root.code.const [()])
end Offline2087.Program
