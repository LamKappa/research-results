import Candidate.PlanWidth
namespace OnlineRTSP.Bit
open Stack Route Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}

variable {sets : ∀ i, List (Bundle (V i))}

omit dv fv in
theorem MenuTime.menuSize (h : MenuTime n s pool P N M) :
    Bounded n (fun i => menuWidth (P i) (pool i)) :=
  (h.ground.data.save h.offers).bound

omit dv fv in
theorem MenuTime.packSize (h : MenuTime n s pool P N M) (l : Calc n s X) :
    Bounded n (fun i => packLimit (P i) (pool i) (X i).length) :=
  ((((h.ground.bound.plus h.menuSize).plus (Bounded.const _ 2)).times
    l.asDisplay.num.bound).plus (Bounded.const _ 1))

omit dv fv in
theorem MenuTime.planSize (h : MenuTime n s pool P N M) (l : Calc n s X) :
    Bounded n (fun i => planLimit (P i) (pool i) (X i).length (N i)) :=
  (((((h.ground.bound.plus (Bounded.const n 7)).times h.count.bound).plus (Bounded.const _ 1)).plus
    (h.packSize l)).plus (Bounded.const _ 1))

theorem Calc.containsTag {u : I → Bool} (h : Calc n s legs) (v : Ready n s u)
    (x : Calc n s a) :
    Ready n s (fun i => decide ((u i,a i) ∈ Route.placements (legs i))) :=
  (v.calc.pair x).member h.placements

theorem MenuTime.issue (h : MenuTime n s pool P N M) (l : Calc n s legs)
    (x : Calc n s a) (r : Calc n s sets) :
    Calc n s (fun i => Route.issue (P i) (legs i) (a i) (sets i)) := by
  have used := l.containsTag (l.code.const true) x
  have choices := (h.offers.atArg x).filter (fun i => openAt (legs i) (a i))
    (fun v ctx => v.fst.use.not.or (used.pull Visit.i ctx))
  unfold Route.issue;apply choices.flatMap
  intro z v ctx
  apply (r.pull Visit.i ctx).map
  intro z' s u
  exact (((x.pull Visit.i ctx).pair v).pull Visit.i u).cons s

omit dv fv in
theorem Calc.shrink {tot : I → Nat} (r : Calc n s sets) (units : Unary n s tot) (m : Unary n s M) :
    Calc n s (fun i => Route.shelf (quoteKeys (tot i) (M i)) Route.costs (fun t => -Route.reward t) (sets i)) := by
  have t := (units.times m).bins.calc
  exact r.shelf (t.cart t) (fun ⦃_ _⦄ _ _ _ v => v.costs.calc)
    (fun ⦃_ _⦄ _ _ _ r => r.reward.ratNeg.calc)

theorem MenuTime.quotes (h : MenuTime n s pool P N M) (l : Calc n s legs) (x : Calc n s X) :
    Calc n s (fun i => Route.quotes (P i) (legs i) (M i) (X i)) := by
  let F := fun i (u : List (V i)) => (u,Route.quotes (P i) (legs i) (M i) u.reverse)
  have tick := (x.asDisplay.num.bound.times h.cap.bound).plus (Bounded.const _ 1)
  have bound := ((((h.packSize x).plus (Bounded.const _ 1)).times (tick.times tick)).plus
    (Bounded.const _ 1))
  have size := (x.reverse.bound.plus bound).plus (Bounded.const _ 1)
  have out : Calc n s (fun i => F i (X i).reverse) := by
    have empty : Calc n s (fun i => ([] : Bundle (V i))) := PT.const x.input .tip
    refine x.reverse.scan F (x.blank.pair empty.singleton) ?_ ?_
    · apply (size.reindex Visit.i).le
      intro j
      have a : j.prev.Sublist (X j.i).reverse := by rw [j.eq];exact List.sublist_append_left ..
      have r := sub_width a
      have len : j.prev.reverse.length ≤ (X j.i).length :=
        by rw [List.length_reverse];have e := j.steps;rw [List.length_reverse] at e;exact e
      unfold F;rw [width_pair]
      exact Nat.add_le_add (Nat.add_le_add r (quotes_width (h.ground.full _) len _ _ _)) (Nat.le_refl _)
    · intro z v t ctx
      have g := h.pull Visit.i ctx
      have prev := t.fst
      have now := prev.append v.singleton
      have input := g.issue (l.pull Visit.i ctx) v t.snd
      have step := input.shrink (prev.asDisplay.num.plus (v:=fun _ => 1) (ctx.const [()])) g.cap
      apply (now.pair step).same
      intro j
      simp only [F,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.singleton_append,Route.quotes,List.length_reverse]
  exact out.snd.same (fun i => by simp only [F,List.reverse_reverse])

end OnlineRTSP.Bit
