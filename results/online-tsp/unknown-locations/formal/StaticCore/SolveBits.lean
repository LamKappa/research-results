import StaticCore.EllTrace
namespace OnlineRTSP.Bit
open Stack Polytope
variable {I J : Type} {n : I → Nat} {s : I → Expr} {D : I → Type}
    [cd : ∀ i, Codec (D i)]
    {vs l : ∀ i, List (D i)} {x y : ∀ i, Vec (D i)}
    {M : ∀ i, Matrix (D i)} {R B K : I → Rat} {a : ∀ i, Ellipsoid (D i)}
    {u v : ∀ i, D i}

variable {q : ∀ i, Separator (D i)} {m : ∀ i, Option (Ellipsoid (D i))}

def Separating (n : I → Nat) (s : I → Expr) (vs : ∀ i, List (D i))
    (q : ∀ i, Separator (D i)) :=
  ∀ ⦃J : Type⦄ ⦃z : J → Expr⦄ (p : J → I) (v : ∀ j, Vec (D (p j))),
    Ready (fun j => n (p j)) z (fun j => s (p j)) →
    Apply (fun j => n (p j)) z v →
    Calc (fun j => n (p j)) z (fun j => (q (p j) (v j)).map (Stored.save (vs (p j))))

theorem Separating.pull (t : Separating n s vs q) (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Separating (fun j => n (p j)) z (fun j => vs (p j)) (fun j => q (p j)) :=
  fun ⦃_ _⦄ u v e g => t (fun j => p (u j)) v (ctx.pull u e) g

abbrev Hessian (D : Type) := Stored.Table D Rat × Stored.Grid D Rat

variable [dd : ∀ i, DecidableEq (D i)] [fd : ∀ i, Faithful (D i)]

theorem Separating.hop (t : Separating n s vs q) (pool : Pool n s vs)
    (d : Calc n s l) (r : Ready n s R) (h : EllData n s vs a) :
    Calc n s (fun i => (Bit.hop (l i) (R i) (a i) (q i (a i).center)).map (shapeBits (vs i))) := by
  have w := t id (fun i => (a i).center) (PT.id d.input) (h.center pool)
  refine w.casesOf (fun i choice => (Bit.hop (l i) (R i) (a i) choice).map
    (shapeBits (vs i))) (Calc.some h) ?_
  intro J z p y _ ctx normal
  have keys := pool.pull p ctx
  exact (h.pull p ctx).motion keys (d.pull p ctx) (r.pull p ctx)
    (keys.lookup normal (ctx.const (0:Rat)).calc)

theorem Separating.move (t : Separating n s vs q) (pool : Pool n s vs)
    (d : Calc n s l) (r : Ready n s R) (h : Calc n s (fun i => (m i).map (shapeBits (vs i)))) :
    Calc n s (fun i => (stepE (l i) (R i) (q i) (m i)).map (shapeBits (vs i))) := by
  apply h.casesOf (fun i a => (stepE (l i) (R i) (q i) a).map (shapeBits (vs i)))
  · exact PT.const d.input .tip
  · intro J z p y _ ctx point
    exact (t.pull p ctx).hop (pool.pull p ctx) (d.pull p ctx) (r.pull p ctx) point

theorem Separating.inspect (t : Separating n s vs q) (pool : Pool n s vs)
    (h : Calc n s (fun i => (m i).map (shapeBits (vs i)))) :
    Calc n s (fun i => ((m i).bind (inspectE (q i))).map (Stored.save (vs i))) := by
  apply h.casesOf (fun i a => (a.bind (inspectE (q i))).map (Stored.save (vs i)))
  · exact PT.const h.input .tip
  · intro J z p y _ ctx point
    have data : EllData (fun j => n (p j)) z (fun j => vs (p j)) y := point
    have test := t p (fun j => (y j).center) ctx (data.center (pool.pull p ctx))
    have nil : Calc (fun j => n (p j)) z
        (fun j => (none : Option (Stored.Table (D (p j)) Rat))) := PT.const ctx.input .tip
    apply (Calc.ifThen test.isSome nil (Calc.fst data).some).same
    intro j
    simp only [Option.isSome_map,Option.bind_some,inspectE]
    split <;> rfl

theorem Separating.solve (t : Separating n s vs q) (pool : Pool n s vs)
    (d : Calc n s l) (r : Ready n s R) (b : Ready n s B) (pos : ∀ i, 0<R i) :
    Calc n s (fun i => (Polytope.solve (l i) (R i) (B i) (q i)).map (Stored.save (vs i))) := by
  let h := fun i => (l i).length
  let c := fun i => attempts (h i) (B i) (R i)
  let run := fun i j => repeatN (stepE (l i) (R i) (q i))
    (some (Polytope.initial (D i) (h i) (B i))) j
  let G := fun i j => (run i j).map (shapeBits (vs i))
  have j := d.asDisplay.num
  have v := ((Bounded.const n 8).times (bounded_sweep j b r)).plus (Bounded.const n 7)
  have m := foot pool.bound v
  have limit := (m.plus (foot pool.bound m)).plus (Bounded.const n 3)
  have clock := j.tries b r
  have fuel := clock.sub (d.code.const 1)
  have a : Calc n s (fun i => G i (c i-1)) := by
    apply fuel.walk G (Calc.some (EllData.start pool d b)) limit
    · intro i k bound
      exact run_width _ _ _ _ _ (pos i) (Nat.le_trans bound (Nat.sub_le ..))
    · intro J z p k _ ctx _ old
      exact (t.pull p ctx).move (pool.pull p ctx) (d.pull p ctx) (r.pull p ctx)
        (m:=fun v => run (p v) (k v)) old
  have result := t.inspect pool (m:=fun i => run i (c i-1)) a
  have nil : Calc n s (fun i => (none : Option (Stored.Table (D i) Rat))) :=
    PT.const d.input .tip
  apply (Calc.ifThen clock.value.zero nil result).same
  intro i
  simp only [run,c,h,Polytope.solve]
  cases attempts (l i).length (B i) (R i) with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel,run_exact];rfl

end OnlineRTSP.Bit
