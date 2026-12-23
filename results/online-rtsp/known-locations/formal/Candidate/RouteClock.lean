import Candidate.PrefixStorage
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

variable {extra : ∀ i, Pass (V i)}

omit dv fv in
theorem MenuTime.axis (h : MenuTime n s pool P N M) (first : Calc n s a) :
    Apply n s (fun i => (P i).space.d (a i)) :=
  fun ⦃_ _⦄ p _ ctx v => ((h.length.pull p ctx).dist (first.pull p ctx) v).calc

omit dv fv in
theorem MenuTime.gaps (h : MenuTime n s pool P N M) (x : Calc n s X)
    (kernel : Apply n s sub) (k : Nat) :
    Calc n s (fun i => gapPlans (P i) (X i) (sub i) k) := by
  unfold gapPlans
  apply x.flatMap
  intro z u ctx
  have keys := x.pull Visit.i ctx
  have r := (h.pull Visit.i ctx).axis u
  have prev := kernel.pull Visit.i ctx
  apply keys.flatMap
  intro z' v next
  have a := keys.pull Visit.i next
  have c := r.pull Visit.i next
  have t := prev.pull Visit.i next
  exact (t.atArg (a.front c v)).combine (t.atArg (a.strip c v)) k

theorem MenuTime.slices (h : MenuTime n s pool P N M) (x : Calc n s X)
    (kernel : Apply n s sub) (ok : ∀ i, Safe (P i) (sub i)) (k q : Nat) :
    Calc n s (fun i => Route.slices (P i) (X i) (sub i) k q (N i) (M i)) := by
  unfold Route.slices
  apply x.flatMap
  intro z o ctx
  have data := h.pull Visit.i ctx
  exact data.runLevels (x.pull Visit.i ctx) (data.axis o)
    (kernel.pull Visit.i ctx) (fun j => ok j.i) k q

theorem MenuTime.generation (h : MenuTime n s pool P N M)
    (proof : ∀ k, Apply n s (fun i => extra i k)) (k : Nat) :
    Apply n s (fun i => generate (P i) (N i) (M i) (extra i) k) := by
  induction k with
  | zero =>
    intro J z p x ctx a
    have g := h.pull p ctx
    exact g.table a 0 (g.direct a 0)
  | succ k ih =>
    intro J z p x ctx a
    have data := h.pull p ctx
    have seed := data.direct a (k+1)
    have gaps := data.gaps a (ih.pull p ctx) (k+1)
    have plus := proof (k+1) p x ctx a
    exact data.table a (k+1) ((seed.append gaps).append plus)

theorem MenuTime.solve (h : MenuTime n s pool P N M) (q j : Nat) :
    ∀ k, Apply n s (fun i => Route.solve (P i) q (N i) (M i) j k) := by
  induction j with
  | zero =>
    apply h.generation (extra:=fun i => emptyPass (V i))
    intro k J z p x ctx _
    exact PT.const ctx.input .tip
  | succ j ih =>
    apply h.generation (extra:=fun i => incoming (P i) q (N i) (M i)
        (Route.solve (P i) q (N i) (M i) j))
    intro k J z p x ctx data
    exact (h.pull p ctx).slices data ((ih (k+2*q)).pull p ctx)
      (fun _ => solve_safe _ _ _ _ _ _) k q

theorem MenuTime.book (h : MenuTime n s pool P N M) (x : Calc n s X)
    (spec : Accuracy) (k : Nat) :
    Calc n s (fun i => Route.book (P i) (X i) spec k (N i) (M i)) :=
  (h.solve spec.q spec.rounds k).atArg x

end OnlineRTSP.Bit
