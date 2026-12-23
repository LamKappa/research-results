import Candidate.ReadStage
namespace OnlineRTSP.Bit
open Stack Geo Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool : ∀ i, List (V i)} {se : ∀ i, List (Ball (V i))}
    {d : ∀ i, Space (V i)} {o x y : ∀ i, V i} {u v : ∀ i, Ball (V i)}
    {g : ∀ i, Graph (V i)} {a b : ∀ i, Stage (V i)} {T delta : I → Rat}


theorem Calc.cart {A B : I → Type} [∀ i, Codec (A i)] [∀ i, Codec (B i)]
    {p : ∀ i, List (A i)} {q : ∀ i, List (B i)} (f : Calc n s p) (g : Calc n s q) :
    Calc n s (fun i => Geo.cart (p i) (q i)) := by
  unfold Geo.cart;apply f.flatMap
  intro z u ctx
  apply (g.pull Visit.i ctx).map
  intro _ v next;exact (u.pull Visit.i next).pair v

theorem Ground.pairDelay (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T) :
    Ready n s (fun i => pairTimes (d i) (se i) (a i) (T i)) := by
  apply Calc.use
  unfold pairTimes
  apply (h.seeds.cart h.seeds).map
  intro z e ctx
  have v := t.pull Visit.i ctx
  have data := h.pull Visit.i ctx
  have p := fun j : Visit (fun i => Geo.cart (se i) (se i)) => cart_mem.mp j.mem
  have ⟨r1,f1⟩ := v.index e.fst (fun j => (p j).1)
  have ⟨r2,f2⟩ := v.index e.snd (fun j => (p j).2)
  have w := (data.speed v e.fst (fun j => (p j).1)).ratAdd
    (data.speed v e.snd (fun j => (p j).2))
  have rem := ((data.metric.dist e.fst.fst e.snd.fst).ratSub r1).ratSub r2
  have d0 := (endAt.pull Visit.i ctx).ratSub v.time
  exact ((f1.eq f2).ite d0 ((w.const 0).ratMax (rem.ratDiv w))).calc.same
    (fun j => by simp only [delayPair,decide_eq_true_eq])

theorem Ground.pointDelay (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T) :
    Ready n s (fun i => pointTimes (d i) (pool i) (se i) (a i) (T i)) := by
  apply Calc.use
  unfold pointTimes
  apply (h.seeds.cart h.vertices.data).map
  intro z e ctx
  have v := t.pull Visit.i ctx
  have data := h.pull Visit.i ctx
  have r := (v.index e.fst (fun j => (cart_mem.mp j.mem).1)).1
  have w := data.speed v e.fst (fun j => (cart_mem.mp j.mem).1)
  have d := data.metric.dist e.fst.fst e.snd
  have d0 := (endAt.pull Visit.i ctx).ratSub v.time
  exact ((r.ratLt d).ite ((d.ratSub r).ratDiv w) d0).calc

theorem Ground.duration (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T) :
    Ready n s (fun i => delay (d i) (pool i) (se i) (a i) (T i)) := by
  have prices := (h.pairDelay t endAt).append (h.pointDelay t endAt)
  have ident : Apply n s (fun _ (x : Rat) => x) := fun ⦃_ _⦄ _ _ _ a => a
  exact (prices.calc.cheapest (endAt.ratSub t.time).calc ident).use

theorem Ground.collision (h : Ground n s d pool se) (t : Scan n s se a) :
    Calc n s (fun i => closing (d i) (se i) (a i)) := by
  unfold closing
  apply (h.seeds.cart h.seeds).find
  intro z e ctx
  have v := t.pull Visit.i ctx
  have data := h.pull Visit.i ctx
  have ⟨r1,f1⟩ := v.index e.fst (fun j => (cart_mem.mp j.mem).1)
  have ⟨r2,f2⟩ := v.index e.snd (fun j => (cart_mem.mp j.mem).2)
  have distinct := (f1.eq f2).not
  have close := (data.metric.dist e.fst.fst e.snd.fst).ratLe (r1.ratAdd r2)
  exact (distinct.and close).same (fun i => by simp [touch,decide_not])

theorem index_price {X : Type} [DecidableEq X] (l : List X) (a : X) :
    prior a l=l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.idxOf_cons]
    by_cases e : b=a
    · subst b;simp [prior,countMarker]
    · simp [prior,e,countMarker] at ih ⊢
      exact ih

theorem Calc.indexPrice {A : I → Type} [∀ i, Codec (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Faithful (A i)] {l : ∀ i, List (A i)} {x : ∀ i, A i}
    (h : Calc n s l) (u : Calc n s x) :
    Ready n s (fun i => (l i).idxOf (x i)) := by
  have test := h.map (fun i v => !decide (v=x i))
    (fun v ctx => (v.eq (u.pull Visit.i ctx)).not.calc)
  exact test.use.marker.fst.same (fun _ => index_price ..)

theorem Ground.ordered (h : Ground n s d pool se) (t : Scan n s se a) :
    Calc n s (fun i => Geo.collision (d i) (pool i) (se i) (a i)) := by
  have raw := h.collision t
  apply raw.option (fun i c => c.map (byNumber (pool i) (a i)))
  · exact PT.const raw.input .tip
  · intro J z p x e ctx pair
    have part := t.pull p ctx
    have list := h.vertices.data.pull p ctx
    have left := list.indexPrice (part.index pair.fst (fun j => (close_spec (e j)).1)).2.fst
    have right := list.indexPrice (part.index pair.snd (fun j => (close_spec (e j)).2.1)).2.fst
    exact (Calc.ifThen (left.le right) pair (pair.snd.pair pair.fst)).some.same
      (fun j => by simp only [byNumber,Option.map_some,decide_eq_true_eq])

theorem Ground.merge (h : Ground n s d pool se) (t : Scan n s se a) :
    Scan n s se (fun i => resolve (d i) (pool i) (se i) (a i)) := by
  let r := fun i (m : Option (Ball (V i) × Ball (V i))) =>
    frame (se i) (match m with
      | none => a i
      | some z => absorb (a i) z.1 z.2)
  have run := (h.ordered t).option r t (by
    intro J z p x e ctx pair
    exact (t.pull p ctx).absorb (h.seeds.pull p ctx) pair.fst pair.snd
      (fun j => (collision_spec (e j)).1) (fun j => (collision_spec (e j)).2.1))
  apply run.same
  intro i;dsimp only [r,resolve];cases Geo.collision (d i) (pool i) (se i) (a i) <;> rfl

theorem Ground.tick (h : Ground n s d pool se) (t : Scan n s se a) (endAt : Ready n s T) :
    Scan n s se (fun i => Geo.tick (d i) (pool i) (se i) (a i) (T i)) :=
  h.merge (t.inflate h (h.duration t endAt))

end OnlineRTSP.Bit
