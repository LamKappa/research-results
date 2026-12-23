import StaticCore.MinimumPairs
import StaticCore.FiniteFlow
namespace OnlineRTSP.Stored
open Network Join Polytope

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    (pool : List V) (edges : List E) (p : Instance V E) (w : E → Nat)

def feasible (B : Nat) : List E → Bool
  | [] => (detector pool p [] zero).isNone
  | i::l => (finiteSolver edges (i::l) (radius (i::l) w) 2
      (query (detector pool) (i::l) p w B i)).isSome

theorem feasible_eq (all : ∀ v, v ∈ pool) (cover : ∀ e, e ∈ edges) :
    feasible pool edges p w=decision (Flow.detect pool) p w := by
  funext B l
  cases l with
  | nil => rw [feasible,detector_eq pool all,decision]
  | cons i l => rw [feasible,solver_eq edges _ cover,detector_eq pool all,decision]

def minimum (l : List E) :=
  let cost := lookup 0 (save edges w)
  let ok := feasible pool edges p cost
  let bound := binaryMin (fun B => ok B l) (totalBits cost l)
  prune (ok bound) l l

theorem minimum_eq (all : ∀ v, v ∈ pool) (cover : ∀ e, e ∈ edges) (l : List E) :
    minimum pool edges p w l=cheapestJoin (Flow.detect pool) p l w := by
  simp only [minimum,cheapestJoin,exact_table cover,feasible_eq pool edges p _ all cover]

structure Names (V : Type) where
  names : Table V V
  free : List V

def codes (m : Marking V) : Names V := ⟨save pool m.label,m.free⟩
def parts (root : V) (c : Names V) : Marking V := ⟨lookup root c.names,c.free⟩
theorem label_correct (all : ∀ v, v ∈ pool) (root : V) (m : Marking V) :
    parts root (codes pool m)=m := by simp only [codes,parts,exact_table all]

def merge (vs : List V) (root : V) (f : Edge V → Rat) : Nat → Names V → Graph V
  | 0,_ => []
  | k+1,c =>
    let m := parts root c
    match cheapestEdge f (menu vs m) with
    | none => []
    | some e => e::merge vs root f k (codes pool (link root m e))

theorem merge_eq (all : ∀ v, v ∈ pool) (vs : List V) (r : V) (f : Edge V → Rat)
    (n : Nat) (m : Marking V) :
    merge pool vs r f n (codes pool m) = kruskal vs r f n m := by
  induction n generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [merge,kruskal,label_correct pool all]
    cases cheapestEdge f (menu vs m) with
    | none => rfl
    | some e => simp only [ih]

def smallTree (vs roots : List V) (r : V) (f : Edge V → Rat) :=
  let u := startLabels vs roots r
  merge pool vs r f u.free.length (codes pool u)

theorem tree_eq (all : ∀ v, v ∈ pool) (vs roots : List V) (r : V) (f : Edge V → Rat) :
    smallTree pool vs roots r f=rootedForest vs roots r f := merge_eq pool all vs r f _ _

def pairs (vs : List V) (r : V) (d : Space V) (g : Graph V) :=
  let l := complete vs
  compress (minimum pool (complete pool) (repairing g r r) (Flow.scaled l (fare d)) l)

def travel (vs : List V) (r : V) (d : Space V) :=
  let t := smallTree pool vs [r] r (fare d)
  recordFirst (vs.erase r) (pathOf r (t++pairs pool vs r d t))

omit [DecidableEq V] in
theorem all_edges (all : ∀ v, v ∈ pool) (e : Edge V) : e ∈ complete pool :=
  in_complete.mpr ⟨all _,all _⟩

theorem pairs_eq (all : ∀ v, v ∈ pool) (vs : List V) (r : V) (d : Space V) (g : Graph V) :
    pairs pool vs r d g=minimumPairs pool vs r d g := by
  simp only [pairs,minimumPairs,paritySolver,minimum_eq pool (complete pool) _ _ all (all_edges pool all)]

theorem travel_eq (all : ∀ v, v ∈ pool) (vs : List V) (r : V) (d : Space V) :
    travel pool vs r d=christofides pool vs r d := by
  simp only [travel,tree_eq pool all,pairs_eq pool all,christofides,chOrder,spanning]

theorem tour_correct (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    {vs : List V} {r : V} (includeR : r ∈ vs) (distinct : vs.Nodup) (d : Space V) :
    let Q := travel pool vs r d
    Q.Perm (vs.erase r) ∧
    via d r r Q ≤ 2*sumOn (smallTree pool vs [r] r (fare d)) (fare d) ∧
    (∀ path, (r::path).Perm vs → via d r r Q ≤ 3/2*via d r r path) ∧
    ∀ l x, l.Nodup → CutPoint vs l x → via d r r Q ≤ 3/2*pay l x (fare d) := by
  rw [travel_eq pool all,tree_eq pool all]
  exact static_route d includeR distinct all nd

end OnlineRTSP.Stored
