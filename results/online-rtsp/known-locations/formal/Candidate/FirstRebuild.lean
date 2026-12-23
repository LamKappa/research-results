import Candidate.SailBits
import Candidate.FirstRun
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


omit dv fv in
theorem Calc.completed (value : Calc n s j) :
    Calc n s (fun i => Drive.done (j i).2.1) := by
  have issued := value.snd.fst.filter (fun _ e => e.2.2) (fun e _ => e.snd.snd.use)
  exact issued.map (fun _ z => z.2.1) (fun z _ => z.snd.fst)

theorem Calc.datesOf (value : Calc n s j) : Apply n s (fun i => Drive.reads (j i)) :=
  fun ⦃_ _⦄ p _ ctx v => (value.snd.snd.pull p ctx).lookup (ctx.const (0:Rat)).calc v

theorem Ground.residualOrder (g : Ground n s d pool se) (a : Scan n s se lower)
    (b : Scan n s se upper) (root : Calc n s o) (share : Ready n s q)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i))
    (dates : Apply n s r) (active : Calc n s H) (readings : Apply n s look)
    (target : Calc n s label) (ok : ∀ i, label i ∈ Geo.labelList (se i) (upper i)) :
    Calc n s (fun i =>
      (Geo.groupMoves (d i) (pool i) (se i) (lower i) (upper i) (o i) (H i) (look i) (r i)
        (q i) (label i)).2) := by
  let center := fun i => Geo.center (d i) (se i) (upper i) (o i) (label i)
  have x := g.center b root target
  have when0 := (readings.atArg x).use
  have visible : Apply n s (fun i => Geo.laterThan (r i) (look i (center i))) :=
    fun ⦃_ _⦄ p y ctx v => ((when0.pull p ctx).ratLt (dates p y ctx v).use).calc
  have stage := g.playFirst a b root share visible data target ok
  have old := g.initialRing b root target
  exact (Calc.ifThen (x.member active) stage.snd old).same
    (fun i => by simp only [Geo.groupMoves,decide_eq_true_eq,center];split <;> rfl)

theorem Ground.reset (g : Ground n s d pool se) (a : Scan n s se lower)
    (b : Scan n s se upper) (root : Calc n s o) (share : Ready n s q)
    (data : ∀ i, Geo.Geometry (d i) (pool i) (o i) (se i) (lower i) (upper i) (K i))
    (dates : Apply n s r) (active : Calc n s H) (log : Calc n s j) :
    Apply n s (fun i => Geo.ringOrder (d i) (pool i) (se i) (lower i) (upper i) (o i) (H i)
      (q i) (r i) (j i)) := by
  intro J z p x ctx v
  have base := g.pull p ctx
  have stage := b.pull p ctx
  have house := base.house stage v
  unfold Geo.ringOrder Geo.keptOrders
  apply house.option (fun i u => (u.map (fun v => (Geo.obligations (d (p i))
    (pool (p i)) (se (p i)) (lower (p i)) (upper (p i)) (o (p i)) (H (p i)) (q (p i))
      (r (p i)) (j (p i)) v).2)).getD [])
  · exact PT.const ctx.input .tip
  · intro W y k u eq act point
    let e := fun j => p (k j)
    have comp := ctx.pull k act
    exact (g.pull e comp).residualOrder (a.pull e comp) (b.pull e comp) (root.pull e comp)
      (share.pull e comp) (fun _ => data _) (dates.pull e comp) (active.pull e comp)
      ((log.pull e comp).datesOf) point (fun w => (data _).assembly.coarse.ok.label (eq w))

theorem Ground.sitesChosen (g : Ground n s d pool se) (b : Scan n s se upper)
    (root : Calc n s o) (road : Calc n s line) (share : Ready n s (fun i => proportion (c i).target))
    (cost : Ready n s (fun i => penalty (c i).target)) (J : Nat) :
    Calc n s (fun i => Geo.firstList (d i) (pool i) (se i) (upper i) (o i) (c i) (line i) J) := by
  have all := g.spine b root
  have raw := g.vertices.firstPass g.metric all root (g.faces b) cost
    (Route.fixed _ Route.pairTolerance (Geo.scale_nonnegative J) (by decide +kernel)) road
  have shortened := (all.erase root).record raw
  have zero := share.ratEq (share.const 0)
  have none0 : Calc n s (fun i => ([] : List (V i))) := PT.const share.input .tip
  have selected := Calc.ifThen zero none0 (Calc.ifThen (cost.ratEq (share.const 0)) road shortened)
  exact (Calc.ifThen zero none0 (root.cons selected)).same (fun _ => by
    simp only [Geo.firstList,Geo.firstSites,Geo.opening,Geo.selected,Geo.uniqueVisits,decide_eq_true_eq])

end OnlineRTSP.Bit
