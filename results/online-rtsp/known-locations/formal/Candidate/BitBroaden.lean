import Candidate.OfferPrograms
namespace OnlineRTSP.Bit
open Stack Route Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}


theorem MenuTime.covers (h : MenuTime n s pool P N M) (x : Calc n s X) (r : Calc n s legs) :
    Ready n s (fun i => Route.covers (P i) (X i) (legs i)) := by
  have a := r.placements.everyWith (fun i u => decide (u.2 ∈ X i))
    (fun u ctx => u.snd.member (x.pull Visit.i ctx))
  unfold Route.covers
  apply a.and
  apply x.everyWith
  intro z p ctx
  have row := r.pull Visit.i ctx
  have req := ((h.must.pull Visit.i ctx).atArg p).use
  exact (row.containsTag (ctx.const false) p).or
    (req.not.and (row.containsTag (ctx.const true) p))

theorem MenuTime.fast (h : MenuTime n s pool P N M) (x : Calc n s X) {p : ∀ i, Port (V i)}
    (v : Calc n s p) {f : I → Color → Bool} (c : Apply n s f) :
    Calc n s (fun i => Route.fast (P i).space (X i) (f i) (p i)) := by
  have t := h.ground.twice v.snd.fst x h.length
  have u := Calc.ifThen (c.atArg v.fst).use t t.blank
  exact v.fst.pair (v.snd.fst.pair (u.append v.snd.snd.singleton))

theorem expansion_time (k : Nat) :
    ∀ {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [∀ i, Codec (V i)] [∀ i, DecidableEq (V i)] [∀ i, Faithful (V i)]
    {pool X : ∀ i, List (V i)} {P : ∀ i, Rules (V i)} {N M : I → Nat}
    {u : ∀ i, List (Port (V i))} {f : I → Color → Bool},
    MenuTime n s pool P N M → Calc n s X → Calc n s u → (∀ i, (u i).length ≤ k) →
    Apply n s f → Calc n s (fun i => Route.freshSeries (P i).space (X i) (f i) (u i)) := by
  induction k with
  | zero =>
    intro I n s V cv dv fv pool X P N M u f _ x _ size _
    have e : Calc n s (fun i => ([] : Series (V i))) := PT.const x.input .tip
    exact e.same (fun i => by rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (size i))];rfl)
  | succ k ih =>
    intro I n s V cv dv fv pool X P N M u f h x r size c
    apply r.listCases (fun i => Route.freshSeries (P i).space (X i) (f i))
    · exact PT.const x.input .tip
    · intro J z p v l eq ctx a b
      have data := h.pull p ctx
      have ps := x.pull p ctx
      have ch := c.pull p ctx
      have next : Apply (fun j => n (p j)) z (fun j => Route.ready (f (p j)) (v j).1) := by
        intro Z z' t y arg val
        have cur := ch t y arg val
        have bit := val.eq (a.fst.pull t arg)
        exact (cur.use.and bit.not).calc.same (fun i => by simp only [Route.ready];cases y i <;> cases (v (t i)).1 <;> rfl)
      have len : ∀ j, (l j).length ≤ k := by
        intro j;have lim := size (p j)
        rw [eq,List.length_cons] at lim
        omega
      exact (data.fast ps a ch).cons (ih data ps b len next)

theorem MenuTime.direct (h : MenuTime n s pool P N M) (x : Calc n s X) (k : Nat) :
    Calc n s (fun i => Route.seedRows (P i) (X i) k (M i)) := by
  have options : Calc n s (fun i => listsFrom (coordinates (X i)) k) :=
    ((x.code.const [false,true]).calc.cart (x.cart x)).lists k
  have direct := options.map (fun i => Route.broaden (P i) (X i)) (by
    intro z p ctx
    have f : Apply (fun j => n j.i) z (fun _ (_ : Color) => true) := (p.code.const true).calc.constant
    exact expansion_time k (h.pull Visit.i ctx) (x.pull Visit.i ctx) p
      (fun j => (listsFrom_spec.mp j.mem).2) f)
  have ok := direct.filter (fun i => Route.covers (P i) (X i))
    (fun p ctx => (h.pull Visit.i ctx).covers (x.pull Visit.i ctx) p)
  unfold seedRows
  apply ok.flatMap
  intro z p ctx
  apply ((h.pull Visit.i ctx).quotes p (x.pull Visit.i ctx)).map
  intro _ b c
  exact (p.pull Visit.i c).pair b

end OnlineRTSP.Bit
