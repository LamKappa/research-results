import Candidate.RowProgram
namespace OnlineRTSP.Bit
open Stack Network Route
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}


omit dv fv in
theorem Calc.glue {u : ∀ i, Leg (V i)} (a : Calc n s p) (b : Calc n s u) :
    Calc n s (fun i => Route.glue (p i) (u i)) :=
  a.fst.pair (a.snd.fst.pair (a.snd.snd.append (b.snd.fst.cons b.snd.snd)))

omit dv fv in
theorem Calc.attach (a : Calc n s p) (h : Calc n s legs) :
    Calc n s (fun i => Route.attach (p i) (legs i)) := by
  apply h.listCases (fun i => Route.attach (p i))
  · exact a.singleton.singleton
  · intro J z p v l _ ctx b t
    have u := a.pull p ctx
    have paid := ((u.glue b).cons t).singleton
    have extra := Calc.ifThen (u.fst.eq b.fst) paid paid.blank
    exact ((u.cons (b.cons t)).cons extra).same (fun i => by
      rw [Route.attach];simp only [decide_eq_true_eq])

omit dv fv in
theorem Calc.extras {tails : ∀ i, List (Series (V i))} (a : Calc n s p)
    (h : Calc n s tails) :
    Calc n s (fun i => (tails i).flatMap (Route.attach (p i))) :=
  h.flatMap (fun i => Route.attach (p i)) (fun u ctx => (a.pull Visit.i ctx).attach u)

theorem mix_time (k : Nat) :
    ∀ {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type} [∀ i, Codec (V i)]
      {u v : ∀ i, Series (V i)}, Calc n s u → Calc n s v →
      Calc n s (fun i => mixes k (u i) (v i)) := by
  induction k with
  | zero =>
    intro I n s V C u v a b
    have yes := a.blank.singleton
    exact (Calc.ifThen (a.empty.and b.empty) yes yes.blank).same
      (fun i => by cases u i <;> cases v i <;> rfl)
  | succ k ih =>
    intro I n s V C u v a b
    apply a.listCases (fun i x => mixes (k+1) x (v i))
    · apply b.listCases (fun i y => mixes (k+1) [] y)
      · exact b.blank.singleton
      · intro J z p y l _ _ head tail
        exact head.extras (ih tail.blank tail)
    · intro J z p x l _ ctx head tail
      have right := b.pull p ctx
      apply right.listCases (fun j y => mixes (k+1) (x j::l j) y)
      · exact head.extras (ih tail tail.blank)
      · intro K t q y u _ c second rest
        have first := head.pull q c
        have rem := tail.pull q c
        exact (first.extras (ih rem (second.cons rest))).append
          (second.extras (ih (first.cons rem) rest))

omit dv fv in
theorem Calc.merge (a : Calc n s z) (b : Calc n s y) (k : Nat) :
    Calc n s (fun i => Route.merge k (z i) (y i)) := by
  have tickets := a.snd.append b.snd
  unfold Route.merge
  exact (mix_time k a.fst b.fst).map (fun i w => (w,(z i).2++(y i).2))
    (fun r ctx => r.pair (tickets.pull Visit.i ctx))

omit dv fv in
theorem Calc.combine {l : ∀ i, List (Plan (V i))} (a : Calc n s rows) (b : Calc n s l) (k : Nat) :
    Calc n s (fun i => Route.combine k (rows i) (l i)) := by
  unfold Route.combine;apply a.flatMap
  intro z v ctx
  apply (b.pull Visit.i ctx).flatMap
  exact fun w c => (v.pull Visit.i c).merge w k

end OnlineRTSP.Bit
