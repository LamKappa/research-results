import StaticCore.BitJoinGate
namespace OnlineRTSP.Bit
open Stack Flow Join Network Polytope
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V E : I → Type}
    [cv : ∀ i, Codec (V i)] [ce : ∀ i, Codec (E i)]
    [dv : ∀ i, DecidableEq (V i)] [de : ∀ i, DecidableEq (E i)]
    [fv : ∀ i, Faithful (V i)] [fe : ∀ i, Faithful (E i)]
    {vs : ∀ i, List (V i)} {l : ∀ i, List (E i)}
    {p : ∀ i, Instance (V i) (E i)} {w : ∀ i, E i → Nat}
    {key : ∀ i, List (E i)} {B : I → Nat}
    {f : ∀ i, Current (E i)} {m : ∀ i, Frontier (V i) (E i)}
    {a b : ∀ i, V i} {j : ∀ i, E i}

variable {v : ∀ i, Vec (E i)}

theorem Atlas.query (g : Atlas n s vs key p w)
    (e : Calc n s l) (fb : Calc n s j) (h : Apply n s v) (price : Ready n s B)
    (targets : Calc n s (fun i => (p i).target)) :
    Calc n s (fun i => (Join.query (Flow.detect (vs i)) (l i) (p i) (w i) (B i) (j i) (v i)).map
      (Stored.save (key i))) := by
  have first := e.find (fun i u => decide (v i u<0)) (fun a ctx =>
    (h Visit.i (fun t => t.a) ctx a).use.ratLt (a.code.const 0))
  have second := e.find (fun i u => decide (2<v i u)) (fun a ctx =>
    (a.code.const 2).ratLt (h Visit.i (fun t => t.a) ctx a).use)
  have high := (price.ofNat.ratAdd (price.const (1/2))).ratLt (e.dot h (cents_apply g.costs))
  have fallback := g.finalCut e fb h targets
  have large := (g.edges.data.save (cents_apply g.costs)).some
  have finish := Calc.ifThen high large fallback
  have upper := second.isSome
  have lower := first.isSome
  have u := (g.edges.data.save (second.getD fb).unit).some
  have z := (g.edges.data.save (Calc.scale (price.const (-1)) (first.getD fb).unit)).some
  apply (Calc.ifThen lower z (Calc.ifThen upper u finish)).same
  intro i
  simp only [Join.query,decide_eq_true_eq]
  cases (l i).find? (fun j => decide (v i j<0)) with
  | some a => rfl
  | none =>
    cases (l i).find? (fun j => decide (2<v i j)) with
    | some a => rfl
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
      rw [apply_ite (Option.map (Stored.save (key i)))];rfl

theorem Atlas.separator (g : Atlas n s vs key p w)
    (e : Calc n s l) (fb : Calc n s j) (price : Ready n s B)
    (q : Calc n s (fun i => (p i).target)) :
    Separating n s key (fun i => Join.query (Flow.detect (vs i)) (l i) (p i) (w i) (B i) (j i)) :=
  fun ⦃_ _⦄ u _ ctx v => (g.pull u ctx).query (e.pull u ctx) (fb.pull u ctx) v
    (price.pull u ctx) (q.pull u ctx)

theorem Atlas.decision (g : Atlas n s vs key p w)
    (q : Calc n s (fun i => (p i).target)) (price : Ready n s B) (e : Calc n s l) :
    Ready n s (fun i => Join.decision (Flow.detect (vs i)) (p i) (w i) (B i) (l i)) := by
  apply Calc.use
  apply e.listCases (fun i => Join.decision (Flow.detect (vs i)) (p i) (w i) (B i))
  · have zero : Apply n s (fun i => (Polytope.zero : Vec (E i))) := (q.code.const (0:Rat)).calc.constant
    have empty : Calc n s (fun i => ([] : List (E i))) := PT.const e.input .tip
    have u := (g.rates empty zero).rational q
    exact u.isNone.calc.same (fun i => by simp only [Option.isNone_map,Join.decision])
  · intro J z u x v _ ctx base rest
    have t := g.pull u ctx
    have l := base.cons rest
    have r := l.radius t.costs
    have sep := t.separator l base (price.pull u ctx) (q.pull u ctx)
    have code := sep.solve t.edges l r (r.const 2) (fun _ => (radius_limits ..).1)
    exact code.isSome.calc.same (fun i => by simp only [Option.isSome_map,Join.decision])

theorem Atlas.cheapest (g : Atlas n s vs key p w)
    (q : Calc n s (fun i => (p i).target)) (e : Calc n s l) :
    Calc n s (fun i => cheapestJoin (Flow.detect (vs i)) (p i) (l i) (w i)) := by
  let hit := fun i b => Join.decision (Flow.detect (vs i)) (p i) (w i) b (l i)
  have test : Apply n s hit := by
    intro J z u x ctx a
    exact ((g.pull u ctx).decision (q.pull u ctx) a.use (e.pull u ctx)).calc
  have cap := (e.total g.costs).binaryMin test
  unfold cheapestJoin
  apply e.prune
  intro J z u x ctx a
  exact ((g.pull u ctx).decision (q.pull u ctx) (cap.pull u ctx) a).calc

end OnlineRTSP.Bit
