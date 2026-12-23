import Candidate.PrefixProgram
namespace OnlineRTSP.Bit
open Stack Network Route
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}
    {height : ∀ i, V i → Rat} {sub : ∀ i, Solver (V i)}
    {j : I → Nat} {slot : ∀ i, Option (V i)}


theorem MenuTime.extend (_h : MenuTime n s pool P N M)
    (x : Calc n s X) (r : Apply n s height) (r0 : Apply n s sub)
    (k q : Nat) (old : Calc n s (fun i => savedLevel (P i) (X i) (height i) (sub i)
        k q (N i) (M i) (j i))) (next : Calc n s slot) :
    Calc n s (fun i => fromEach (X i) (height i) (sub i) k q
      (levels (P i) (X i) (height i) (sub i) k q (N i) (M i) (j i)) (slot i)) := by
  have set := x.block r next
  unfold fromEach
  apply (r0.atArg set).append
  apply set.flatMap
  intro z v ctx
  have side := (set.pull Visit.i ctx).strip (r.pull Visit.i ctx) v
  have right := (r0.pull Visit.i ctx).atArg side
  have empty := right.blank
  have left := (old.pull Visit.i ctx).lookup empty v.some
  have hit := left.same
    (a':=fun t : Visit (fun i => block (X i) (height i) (slot i)) => levels (P t.i) (X t.i) (height t.i) (sub t.i) k q (N t.i) (M t.i)
      (j t.i) (Option.some t.a))
    (fun t => Stored.saved _ (key_inside (block_in t.mem)) _)
  exact hit.combine right (k+2*q)

theorem MenuTime.writeLevels (h : MenuTime n s pool P N M)
    (x : Calc n s X) (r : Apply n s height) (r0 : Apply n s sub)
    (k q : Nat) (old : Calc n s (fun i => savedLevel (P i) (X i) (height i) (sub i)
        k q (N i) (M i) (j i))) :
    Calc n s (fun i => savedLevel (P i) (X i) (height i) (sub i) k q (N i) (M i) (j i+1)) := by
  unfold savedLevel
  apply x.addresses.save
  intro J z p u ctx code
  have data := h.pull p ctx
  have subset := (x.pull p ctx).block (r.pull p ctx) code
  have rows := data.extend (x.pull p ctx) (r.pull p ctx) (r0.pull p ctx) k q
    (j:=fun t => j (p t)) (old.pull p ctx) code
  exact data.table subset (k+q) rows

theorem MenuTime.runLevels (h : MenuTime n s pool P N M)
    (x : Calc n s X) (r : Apply n s height) (r0 : Apply n s sub)
    (safe : ∀ i, Safe (P i) (sub i)) (k q : Nat) :
    Calc n s (fun i => levels (P i) (X i) (height i) (sub i) k q
      (N i) (M i) (X i).length none) := by
  let F := fun i t => savedLevel (P i) (X i) (height i) (sub i) k q (N i) (M i) t
  have rooms := (h.allKeys x r (k+q)).bound
  have cap := foot x.addresses.bound ((((h.planSize x).plus (Bounded.const n 1)).times
    rooms).plus (Bounded.const _ 1))
  have start : Calc n s (fun i => F i 0) := by
    unfold F savedLevel
    apply x.addresses.save
    intro J z p t ctx code
    have data := h.pull p ctx
    have subset := (x.pull p ctx).block (r.pull p ctx) code
    exact data.table subset (k+q) ((r0.pull p ctx).atArg subset)
  have all : Calc n s (fun i => F i (X i).length) := by
    apply x.asDisplay.num.walk F start cap
    · intro i t _
      exact level_width (h.ground.full i) (safe i) _ _ _ _ _ _ _
    · intro J z p t _ ctx _ old
      exact (h.pull p ctx).writeLevels (x.pull p ctx) (r.pull p ctx) (r0.pull p ctx)
        k q (j:=t) old
  have blank : Calc n s (fun i => ([] : List (Plan (V i)))) := PT.const x.input .tip
  have addr : Calc n s (fun i => (none : Option (V i))) := PT.const x.input .tip
  exact (all.lookup blank addr).same (fun i => Stored.saved _ (List.mem_cons_self ..) _)

end OnlineRTSP.Bit
