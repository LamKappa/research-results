import Candidate.MovesTime
namespace OnlineRTSP.Geo
open Network

abbrev Group (V : Type) :=
  Ball V × V × List V × List V × Graph V × Rat × List V
abbrev DataSheet (V : Type) :=
  List V × Stored.Table V V × List (Group V)

variable {V : Type} [DecidableEq V]

def group (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (a : Ball V) : Group V :=
  let p := center d se t o a
  let l := cell d pool se t a
  let c := contacts d pool se s t o a
  (a,p,l,c,spanning c p (fare d),Price.mu pool l d,Stored.travel pool l p d)

def description (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V) :
    DataSheet V :=
  (backbone d pool se t o,Stored.save pool (project d se s o),
    (labelList se t).map (group d pool se s t o))

def decompose (d : Space V) (pool : List V) (o : V) (J : Nat) : DataSheet V :=
  let (s,t) := choosePair d pool o J
  description d pool (seeds d pool (sparseFactor J)) s t o

def GroupStatement (d : Space V) (pool : List V) (u : Group V) :=
  let (_,root,l,c,g,p,path) := u
  root ∈ c ∧ c ⊆ l ∧ l ⊆ pool ∧ c.Nodup ∧ l.Nodup ∧
  Local c g ∧ Covers c [root] g ∧
  path.Perm (l.erase root) ∧ p ≤ via d root root path ∧ via d root root path ≤ 3/2*p ∧
  (∀ w, (root::w).Perm l → p ≤ via d root root w)

theorem groups_correct {d : Space V} {pool : List V} {se : List (Ball V)} {s t : Stage V}
    {o : V} {K : Rat} (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool) :
    ∀ u ∈ (description d pool se s t o).2.2, GroupStatement d pool u := by
  intro u m
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
  have root := h.assembly.center mem
  have c := (contact_iff.mp root).1
  have p := Price.prices_for_tour full h.nd (h.nd.filter _) c d
  have f := spanning_valid ((h.nd.filter _).filter _) root (fare d)
  exact ⟨root,List.filter_sublist.subset,List.filter_sublist.subset,
    (h.nd.filter _).filter _,h.nd.filter _,f.1,f.2.1,p.1,p.2.1,p.2.2.1,
    fun _ ord => Price.price_le full d (h.nd.filter _) ord⟩

end OnlineRTSP.Geo
namespace OnlineRTSP.Bit
open Stack Geo Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool : ∀ i, List (V i)} {se : ∀ i, List (Ball (V i))}
    {d : ∀ i, Space (V i)} {o x y : ∀ i, V i} {u v : ∀ i, Ball (V i)}
    {g : ∀ i, Graph (V i)} {a b : ∀ i, Stage (V i)} {T delta : I → Rat}

theorem Ground.bundle (h : Ground n s d pool se) (fine : Scan n s se a) (coarse : Scan n s se b)
    (root : Calc n s o) (chosen : Calc n s u) :
    Calc n s (fun i => group (d i) (pool i) (se i) (a i) (b i) (o i) (u i)) := by
  have p := h.center coarse root chosen
  have l := h.cell coarse chosen
  have c := h.contacts fine coarse root chosen
  have tree := h.vertices.spanning c p h.metric
  have price := h.vertices.price l h.metric
  have order := h.vertices.travel l p h.metric
  unfold group
  exact chosen.pair (p.pair (l.pair (c.pair (tree.pair (price.calc.pair order)))))

theorem Ground.describe (h : Ground n s d pool se) (fine : Scan n s se a) (coarse : Scan n s se b)
    (root : Calc n s o) :
    Calc n s (fun i => description (d i) (pool i) (se i) (a i) (b i) (o i)) := by
  have spine := h.spine coarse root
  have map : Apply n s (fun i => Geo.project (d i) (se i) (a i) (o i)) := by
    intro J z p _ ctx x
    exact (h.pull p ctx).project (fine.pull p ctx) (root.pull p ctx) x
  have cells := (h.labels coarse).map
    (fun i => group (d i) (pool i) (se i) (a i) (b i) (o i)) (by
      intro z u ctx
      exact (h.pull Visit.i ctx).bundle (fine.pull Visit.i ctx) (coarse.pull Visit.i ctx)
        (root.pull Visit.i ctx) u)
  exact spine.pair ((h.vertices.data.save map).pair cells)

theorem Pool.decompose (h : Pool n s pool) (root : Calc n s o)
    (metric : Apply n s (fun i => fare (d i))) (J : Nat) :
    Calc n s (fun i => Geo.decompose (d i) (pool i) (o i) J) := by
  let q := fun i => choosePair (d i) (pool i) (o i) J
  have data := ground_seed h metric (root.code.const (sparseFactor J))
  have xy := h.dyadic root metric J
  have r := data.describe (a:=fun i => (q i).1) (b:=fun i => (q i).2)
    xy.fst xy.snd root
  exact r.same (fun i => by rw [Geo.decompose])

end OnlineRTSP.Bit
