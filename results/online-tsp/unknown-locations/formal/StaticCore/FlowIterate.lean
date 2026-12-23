import StaticCore.AugmentBits
namespace OnlineRTSP.Bit
open Stack Stored Flow Network Join

variable {I J : Type} {n : I → Nat} {s : I → Expr} {V E : I → Type}
    [cv : ∀ i, Codec (V i)] [ce : ∀ i, Codec (E i)]
    [dv : ∀ i, DecidableEq (V i)] [de : ∀ i, DecidableEq (E i)]
    [fv : ∀ i, Faithful (V i)] [fe : ∀ i, Faithful (E i)]
    {vs : ∀ i, List (V i)} {l : ∀ i, List (E i)}
    {p : ∀ i, Instance (V i) (E i)} {w : ∀ i, E i → Nat}
    {f : ∀ i, Current (E i)} {m : ∀ i, Frontier (V i) (E i)}
    {a b : ∀ i, V i} {j : ∀ i, E i}

variable {x : ∀ i, FlowCut (V i) (E i)} {k d : I → Nat}

omit de fe dv fv in
theorem bounded_measure (g : Pool n s vs) (t : Pool n s l) (u : Bounded n k) :
    Bounded n (fun i => measureCut (width (vs i)) (width (l i)) (k i)) := by
  have paid := (Bounded.const n 4).times u
  have a := foot t.bound (paid.plus (Bounded.const n 5))
  have b := foot g.bound (Bounded.const n 3)
  exact ((paid.plus (Bounded.const n 1)).plus
    ((a.plus b).plus (Bounded.const n 1))).plus (Bounded.const n 1)

omit de fe in
theorem Calc.atPoint (h : Calc n s a) : Apply n s (fun i => Join.point (a i)) :=
  fun ⦃_ _⦄ p _ ctx v => (v.eq (h.pull p ctx)).calc

theorem Atlas.increment (g : Atlas n s vs l p w) (ha : Calc n s a) (hb : Calc n s b)
    (t : Calc n s (fun i => cutTable (vs i) (l i) (x i))) :
    Calc n s (fun i => cutTable (vs i) (l i) (Bit.increment (vs i) (p i) (l i) (w i) (a i) (b i) (x i))) := by
  have curr := g.edges.lookup (f:=fun i => (x i).flow) t.snd.fst (ha.code.const (0:Int)).calc
  have r := g.search curr ha
  have dest := ((r.flags g).atArg hb).use
  have first := g.vert.data.save ha.atPoint
  have next := (t.fst.use.add (ha.code.const 1)).calc.pair
    ((g.edges.data.save (r.path g hb)).pair first)
  have old := t.fst.pair (t.snd.fst.pair (g.vert.data.save (r.flags g)))
  apply (Calc.ifThen dest next old).same
  intro i
  simp only [Bit.increment,augment]
  split <;> rfl

theorem Atlas.exhaust (g : Atlas n s vs l p w) (ha : Calc n s a) (hb : Calc n s b)
    (q : Apply n s f) (base : Ready n s d) (fuel : Unary n s k) :
    Calc n s (fun i => cutTable (vs i) (l i)
      (Flow.exhaust (vs i) (p i) (l i) (w i) (a i) (b i) (k i) (f i) (d i))) := by
  let run := fun i j => Flow.exhaust (vs i) (p i) (l i) (w i) (a i) (b i) j (f i) (d i)
  let F := fun i j => cutTable (vs i) (l i) (run i j)
  have cap := (g.current q).plus base.digits
  have wid := cap.plus (fuel.bound.times
      (((Bounded.const n 2).times g.vert.unary.bound).plus (Bounded.const _ 2)))
  have limit := bounded_measure g.vert g.edges wid
  have start := base.calc.pair ((g.edges.data.save q).pair (g.vert.data.save ha.atPoint))
  apply fuel.walk F start limit
  · intro i j e
    let b0 := width (save (l i) (f i)) + digits (d i)
    have cost : FlowCost (f i) b0 :=
      ⟨fun h => Nat.le_trans ((Calc.baseCost g.edges f i).value h) (Nat.le_add_right ..)⟩
    have bound := exhaust_width (vs i) (p i) (l i) (w i) (a i) (b i) (f i) (d i) b0 cost
      (Nat.le_add_left ..) j
    exact cut_width _ _ _ bound (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ e))
  · intro J z u j _ ctx _ y
    have step := (g.pull u ctx).increment (ha.pull u ctx) (hb.pull u ctx)
      (x:=fun t => run (u t) (j t)) y
    exact step.same (fun t => by simp only [F,run,exhaust_succ])

end OnlineRTSP.Bit
