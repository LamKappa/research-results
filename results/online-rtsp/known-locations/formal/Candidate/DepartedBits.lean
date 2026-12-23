import Candidate.FirstHistory
namespace OnlineRTSP.Bit
open Stack Network Deterministic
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

variable {H line done : ∀ i, List (V i)} {look : ∀ i, V i → Rat}

variable {c : I → Cell} {j : ∀ i, Drive.Journal (V i)}
    {rule : ∀ i, Geo.Ball (V i) → List (V i) × List (V i)}
    {price : I → Rat}


theorem Ground.localRest (g : Ground n s d pool se) (b : Scan n s se upper)
    (prior : Calc n s done) (orders : Apply n s left) :
    Apply n s (fun i => Geo.jobsAt (d i) (se i) (upper i) (done i) (left i)) := by
  intro J z p x ctx v
  have blank : Calc (fun j => n (p j)) z (fun j => ([] : List (V (p j)))) := PT.const ctx.input .tip
  have served := v.member (prior.pull p ctx)
  have center := Calc.ifThen served blank v.singleton
  have group := (g.pull p ctx).house (b.pull p ctx) v
  have rest := Calc.ifThen group.isSome (orders p x ctx v) blank
  exact (center.append rest).same (fun _ => by simp only [Geo.jobsAt,Geo.collectLeft,decide_eq_true_eq])

theorem Ground.closeTrip (g : Ground n s d pool se) (b : Scan n s se upper)
    (root : Calc n s o) (prior : Calc n s done) (orders : Apply n s left) (road : Calc n s line)
    (dates : Apply n s r) (now : Ready n s time) :
    Calc n s (fun i => Geo.closeTrip (d i) (se i) (upper i) (o i) (done i) (left i)
      (line i) (r i) (time i)) := by
  have jobs := g.localRest b prior orders
  have calls := (root.cons road).flatMap (fun i => Geo.jobsAt (d i) (se i) (upper i) (done i) (left i))
    (fun v ctx => (jobs.pull Visit.i ctx).atArg v)
  exact g.vertices.finishAt g.metric dates root root now calls

theorem Ground.departed (g : Ground n s d pool se) (a : Scan n s se lower)
    (b : Scan n s se upper) (root : Calc n s o) (share : Ready n s q)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i)) (nn : ∀ i, 0 ≤ q i) (dates : Apply n s r)
    (active : Calc n s H) (B0 : Ready n s B) :
    let report := fun i => Geo.startTrip (d i) (pool i) (se i) (lower i) (upper i)
      (o i) (H i) (q i) (B i) (r i)
    let work := fun i => Geo.ringOrder (d i) (pool i) (se i) (lower i) (upper i)
      (o i) (H i) (q i) (r i) (report i)
    Calc n s report ∧ Apply n s work := by
  have v := g.sail a b root share data nn dates active B0
  exact ⟨v,g.reset a b root share data dates active v⟩

end OnlineRTSP.Bit
