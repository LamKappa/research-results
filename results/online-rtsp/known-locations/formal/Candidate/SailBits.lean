import Candidate.VisitBound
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

variable {H line done : ∀ i, List (V i)} {look : ∀ i, V i → Rat}


theorem Ground.atStop (g : Ground n s d pool se) (a : Scan n s se lower)
    (b : Scan n s se upper) (root : Calc n s o) (share : Ready n s q)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i)) (dates : Apply n s r) (v : Calc n s x)
    (stamp : Ready n s time) :
    Calc n s (fun i => Geo.stopAt (d i) (pool i) (se i) (lower i) (upper i) (o i)
      (q i) (r i) (x i) (time i)) := by
  have notice : Apply n s (fun i => Geo.laterThan (r i) (time i)) :=
    fun ⦃_ _⦄ p y ctx w => ((stamp.pull p ctx).ratLt (dates p y ctx w).use).calc
  unfold Geo.stopAt
  apply (g.house b v).option (fun i A => (A.map (fun y =>
    Geo.visitAt (d i) (pool i) (se i) (lower i) (upper i) (o i)
    (q i) y (r i) (x i) (time i))).getD (0,Drive.centerJob (x i) (r i) (time i)))
  · exact (stamp.const (0:Rat)).calc.pair (v.centerJob stamp notice)
  · intro J z p u eq ctx point
    exact (g.pull p ctx).insideStop (a.pull p ctx) (b.pull p ctx) (root.pull p ctx)
      (share.pull p ctx) (dates.pull p ctx) (stamp.pull p ctx) (fun j => data (p j)) point
      (fun j => (data _).assembly.coarse.ok.label (eq j)) (v.pull p ctx)

theorem Ground.missed (g : Ground n s d pool se) (b : Scan n s se upper)
    (root : Calc n s o) (active : Calc n s H) :
    Ready n s (fun i => Geo.notVisited (d i) (pool i) (se i) (upper i) (o i) (H i)) := by
  apply (g.labels b).sumOn
  intro J z p y ctx v
  have b0 := b.pull p ctx
  have h := g.pull p ctx
  have atC := h.center b0 (root.pull p ctx) v
  have value := h.vertices.price (h.cell b0 v) h.metric
  exact ((atC.member (active.pull p ctx)).ite (ctx.const 0) value).calc.same
    (fun i => by simp only [Geo.missMass,Geo.muAt,decide_eq_true_eq])

theorem Ground.departure (g : Ground n s d pool se) (b : Scan n s se upper)
    (root : Calc n s o) (share : Ready n s q) (active : Calc n s H) (B0 : Ready n s B) :
    Ready n s (fun i => Geo.departure (d i) (pool i) (se i) (upper i) (o i) (H i) (q i) (B i)) := by
  have x := g.vertices.via root root active g.metric
  have left := (B0.const 1).ratSub (g.missed b root active)
  have work := ((B0.const (3/2:Rat)).ratMul share).ratMul left
  exact (((B0.const 1).ratSub B0).ratSub x).ratSub work

theorem Ground.sail (g : Ground n s d pool se) (a : Scan n s se lower)
    (b : Scan n s se upper) (root : Calc n s o) (share : Ready n s q)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i)) (nn : ∀ i, 0 ≤ q i) (dates : Apply n s r)
    (active : Calc n s H) (B0 : Ready n s B) :
    Calc n s (fun i => Geo.startTrip (d i) (pool i) (se i) (lower i) (upper i) (o i)
      (H i) (q i) (B i) (r i)) := by
  let F := fun i => Geo.stopAt (d i) (pool i) (se i) (lower i) (upper i) (o i) (q i)
  have plans : Apply n s (fun i => station (F i) (r i)) := by
    intro J z p x ctx v
    exact (g.pull p ctx).atStop (a.pull p ctx) (b.pull p ctx) (root.pull p ctx)
      (share.pull p ctx) (fun _ => data _) (dates.pull p ctx) v.fst v.snd.use
  obtain ⟨k,w,bound⟩ := g.visitBound a b root share data nn
  exact g.vertices.withCosts (r:=r) (f:=F) g.metric plans w (fun i => bound i (r i))
    root root (g.departure b root share active B0) active
end OnlineRTSP.Bit
