import Candidate.BitBoxes
namespace OnlineRTSP.Bit
open Stack Polytope
variable {I J : Type} {n : I → Nat} {s : I → Expr} {D : I → Type}
    [cd : ∀ i, Codec (D i)]
    {vs l : ∀ i, List (D i)} {x : ∀ i, Vec (D i)}
    {B K H R Z : I → Nat} {eps : I → Rat} {w : ∀ i, D i → Nat} {u : ∀ i, D i}
    {plane : ∀ i, Plane (D i)} {sep : ∀ i, SelectRule (D i)}

variable [dd : ∀ i, DecidableEq (D i)] [fd : ∀ i, Faithful (D i)]

theorem Pool.normalStep (pool : Pool n s vs) (d : Calc n s l) (base : Calc n s u)
    (given : Calc n s (fun i => storePlane (vs i) (plane i))) :
    Calc n s (fun i => Stored.save (vs i) (safeNormal (l i) (u i) (plane i))) := by
  have f := pool.coeffs given
  have abs : Apply n s (fun i v => Polytope.mag (normal (plane i) v)) :=
    fun ⦃_ _⦄ p x ctx z => (f p x ctx z).use.magnitude.calc
  have total := d.sumOn abs
  apply (Calc.ifThen ((base.code.const 1).ratLe total)
    (pool.data.save f) (pool.data.save base.unit)).same
  intro i;rw [safeNormal,apply_ite (Stored.save _)];simp only [decide_eq_true_eq];rfl

omit dd fd in
theorem inquire_formula {X : Type} [DecidableEq X] (p l : List X) (u : X) (b : Nat) (e : Rat)
    (f : Vec X → Option (Plane X)) (x : Vec X) :
    let low := l.find? (fun v => decide (x v<0))
    let high := l.find? (fun v => decide ((b:Rat)+e<x v))
    (if low.isSome then some (Stored.save p (scale (-1) (unit (low.getD u)))) else
      if high.isSome then some (Stored.save p (unit (high.getD u))) else
       (f x).map (fun a => Stored.save p (safeNormal l u a))) =
        (inquire l u b e f x).map (Stored.save p) := by
  simp only [inquire]
  cases l.find? (fun v => decide (x v<0)) with
  | some x => rfl
  | none =>
    cases l.find? (fun v => decide ((b:Rat)+e<x v)) with
    | some v => rfl
    | none => simp only [Option.isSome_none,Bool.false_eq_true,ite_false,Option.map_map];rfl

omit dd fd in
theorem find_over (d : Calc n s l) (r : Ready n s eps) (h : Apply n s x) :
    Calc n s (fun i => (l i).find? (fun a => decide (eps i<x i a))) :=
  d.find (fun i a => decide (eps i<x i a))
    (fun a c => (r.pull Visit.i c).ratLt (h Visit.i (fun j => j.a) c a).use)

omit dd fd in
theorem find_negative (d : Calc n s l) (h : Apply n s x) :
    Calc n s (fun i => (l i).find? (fun a => decide (x i a<0))) :=
  d.find (fun i a => decide (x i a<0))
    (fun a c => (h Visit.i (fun j => j.a) c a).use.ratLt (c.const 0))

theorem SelectTime.inquiry (t : SelectTime n s vs sep) (pool : Pool n s vs)
    (d : Calc n s l) (base : Calc n s u) (h : Ready n s B) (r : Ready n s eps) :
    Separating n s vs (fun i => inquire (l i) (u i) (B i) (eps i) (sep i (eps i))) := by
  intro J z p v ctx x
  have items := d.pull p ctx
  have all := pool.pull p ctx
  have point := base.pull p ctx
  have amt := h.ofNat.ratAdd r
  have low := find_negative items x
  have high := find_over items (amt.pull p ctx) x
  have row := t p (fun j => eps (p j)) v ctx (r.pull p ctx) x
  have ans := Calc.transformOpt (I:=J) (X:=fun j => Plane (D (p j)))
    (t:=fun j => sep (p j) (eps (p j)) (v j)) (f:=fun j => storePlane (vs (p j)))
    (B:=fun j => Stored.Table (D (p j)) Rat) row (fun i w => Stored.save (vs (p i)) (safeNormal (l (p i)) (u (p i)) w))
    (fun q plane _ e given => (all.pull q e).normalStep (plane:=plane) (items.pull q e) (point.pull q e) given)
  have u1 := (all.data.save (Calc.scale (ctx.const (-1)) (low.getD point).unit)).some
  have u2 := (all.data.save (high.getD point).unit).some
  exact (Calc.ifThen low.isSome u1 (Calc.ifThen high.isSome u2 ans)).same
    (fun j => inquire_formula (vs (p j)) (l (p j)) (u (p j)) (B (p j)) (eps (p j))
      (sep (p j) (eps (p j))) (v j))

theorem SelectTime.test (t : SelectTime n s vs sep) (pool : Pool n s vs)
    (d : Calc n s l) (base : Calc n s u) (h : Ready n s B) (k : Ready n s K) :
    Ready n s (fun i => inspect (vs i) (u i) (l i) (B i) (K i) (sep i)) := by
  have cnt := d.asDisplay.num
  have w := t.inquiry pool d base h (cnt.separation k)
  have res := w.solve pool d (cnt.tol k) (h.ofNat.ratAdd (h.const 1)) (fun _ => (tolerance_spec ..).1)
  exact res.isSome.same (fun i => by simp only [inspect,yes,Stored.solver_eq _ _ (pool.full i),Option.isSome_map])

theorem SelectTime.binary (t : SelectTime n s vs sep) (pool : Pool n s vs)
    (d : Calc n s l) (base : Calc n s u) (h : Ready n s B) (k : Ready n s K)
    (cap : Ready n s H) (cost : Apply n s w) :
    Apply n s (fun i => objectiveTest (vs i) (u i) (l i) (B i) (K i) (H i) (sep i) (w i)) := by
  intro J z p val ctx j
  have all := pool.pull p ctx
  have items := d.pull p ctx
  have row := all.data.budgetRow (cost.pull p ctx) (cap.grid.pull p ctx) j.use
  have new := (t.pull p ctx).extra all items row
  have height := k.add (cap.grid.mul (d.total cost))
  exact (new.test all items (base.pull p ctx) (h.pull p ctx) (height.pull p ctx)).calc

end OnlineRTSP.Bit
