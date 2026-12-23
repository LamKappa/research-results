import Candidate.CircleBits
namespace OnlineRTSP.Bit
open Stack Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}
variable {R q B cost bill : I → Rat} {st : ∀ i, List (V i × Rat)} {at0 : I → Rat}


theorem Pool.stepOut (base : Pool n s pool) (vertices : Calc n s vs) (jobs : Calc n s need)
    (links : Calc n s fixes) (root : Calc n s o) (metric : Apply n s (fun i => fare (d i)))
    (notice : Apply n s pending) (share : Ready n s q)
    (eligible : ∀ i, Geo.Eligible (vs i) (need i) (fixes i) (o i)) :
    Apply n s (fun i => Geo.stepOut (d i) (pool i) (vs i) (need i) (fixes i) (o i) (pending i) (q i)) := by
  intro J z p x ctx v
  have h := base.pull p ctx
  have ring := jobs.pull p ctx
  have link := links.pull p ctx
  have center := root.pull p ctx
  have costs := metric.pull p ctx
  have marks := h.turnMarks ring center costs (share.pull p ctx) v.use
  exact h.sortie (vertices.pull p ctx) ring center link marks costs (notice.pull p ctx)
    (fun _ => (eligible _).prepared ..)

theorem Pool.turnChoice (base : Pool n s pool) (vertices : Calc n s vs) (jobs : Calc n s need)
    (links : Calc n s fixes) (root : Calc n s o) (metric : Apply n s (fun i => fare (d i)))
    (notice : Apply n s pending) (share : Ready n s q) (amount : Ready n s B)
    (eligible : ∀ i, Geo.Eligible (vs i) (need i) (fixes i) (o i)) :
    Calc n s (fun i => Geo.turnChoice (d i) (pool i) (vs i) (need i) (fixes i) (o i)
      (pending i) (q i) (B i)) := by
  have c := base.stepOut vertices jobs links root metric notice share eligible
  have bill : Apply n s (fun i z => Excursion.outlay (d i) (o i) (B i)
      (Geo.stepOut (d i) (pool i) (vs i) (need i) (fixes i) (o i) (pending i) (q i) z)) :=
    fun ⦃_ _⦄ p x ctx v => ((base.pull p ctx).outlay (root.pull p ctx) (metric.pull p ctx)
      (amount.pull p ctx) (c p x ctx v)).calc
  have inputs := (base.offsets jobs root metric share).calc
  have total := (base.via root root jobs metric).calc
  have picked := inputs.cheapest (inputs.headD total) bill
  exact c.atArg picked

end OnlineRTSP.Bit
