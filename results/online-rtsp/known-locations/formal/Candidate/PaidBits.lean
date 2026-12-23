import Candidate.PaidTrial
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

variable {se : ∀ i, List (Geo.Ball (V i))} {lower upper : ∀ i, Geo.Stage (V i)}
    {label : ∀ i, Geo.Ball (V i)} {r : ∀ i, V i → Rat} {time K : I → Rat}
    {left : ∀ i, V i → List (V i)}


omit dv fv in
theorem Pool.trialLoss (base : Pool n s pool) (jobs : Calc n s need) (root : Calc n s o)
    (metric : Apply n s (fun i => fare (d i))) (share : Ready n s q) (plans : Calc n s rides) :
    Ready n s (fun i => Geo.trialLoss (d i) (o i) (need i) (q i) (rides i)) := by
  have len := base.via root root jobs metric
  exact (base.outlay root metric (len.ratMul share) plans).ratSub
    (((share.const 1).ratSub share).ratMul len)

theorem Pool.bought (base : Pool n s pool) (vertices : Calc n s vs) (jobs : Calc n s need)
    (links : Calc n s fixes) (root : Calc n s o) (metric : Apply n s (fun i => fare (d i)))
    (notice : Apply n s pending) (share : Ready n s q)
    (eligible : ∀ i, Geo.Eligible (vs i) (need i) (fixes i) (o i)) :
    Calc n s (fun i => Geo.bought (d i) (pool i) (vs i) (need i) (fixes i) (o i)
      (pending i) (q i)) := by
  have len := base.via root root jobs metric
  have tour := base.turnChoice vertices jobs links root metric notice share (len.ratMul share) eligible
  have bill := base.trialLoss jobs root metric share tour
  have no : Calc n s (fun i => ([] : List (V i))) := PT.const jobs.input .tip
  have stay := no.pair jobs
  have win := bill.ratLe (share.ratMul len)
  exact (Calc.ifThen (len.ratEq (share.const 0)) stay (Calc.ifThen win tour stay)).same
    (fun _ => by simp only [Geo.bought,decide_eq_true_eq])

theorem Ground.purchase (base : Ground n s d pool se)
    (a : Scan n s se lower) (b : Scan n s se upper) (root : Calc n s o)
    (notice : Apply n s (fun i => Geo.laterThan (r i) (time i))) (orders : Apply n s left)
    (target : Calc n s label) (share : Ready n s idx)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i))
    (roster : ∀ i, Geo.Inventory (d i) (pool i) (se i) (upper i) (o i) (left i))
    (hit : ∀ i, label i ∈ Geo.labelList (se i) (upper i)) :
    Calc n s (fun i => Geo.purchase (d i) (pool i) (se i) (lower i) (upper i)
      (o i) (label i) (r i) (time i) (left i) (idx i)) := by
  have h i := Geo.eligible_at (data i) (hit i) ((roster i).once _ (hit i))
    ((roster i).localMarks _ (hit i)) ((roster i).offRoot _ (hit i))
  have frac : Ready n s (fun i => Route.fraction (idx i)) :=
    share.ofNat.ratDiv (share.const 40)
  have cell := base.cell b target
  have center := base.center b root target
  have need := orders.atArg center
  have tree := base.contacts a b root target
  have v := base.vertices.bought cell need tree center base.metric notice frac h
  exact (base.vertices.trialLoss need center base.metric frac v).calc.pair v

end OnlineRTSP.Bit
