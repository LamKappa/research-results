import RP.SF167.RouteList
import RP.SF167.RowLedger
namespace R67.ForestDP
open Finset
variable {V E D R : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) {w : Leaf V E} {es : List E}
    {g : Net V E D} {A : Finset V} {a : Input V E R}


def usedToward (vs : List V) (es : List E) (i : E) (x r : V) :=
  !(seen ends vs (removeAll es i) x r)

def built [AddCommMonoid R] [One R] [LinearOrder R] (vs : List V) (es : List E)
    (anchors : List V) (w : E → R) (p : V → R) : Input V E R where
  vertices := vs
  ends := ends
  allowed v := vs.filter (fun r => seen ends vs es v r &&
    decide (r ∈ anchors ∨ p v ≤ p r))
  pairCost i x y :=
    if x=y then w i else
      if usedToward ends vs es i (ends i).1 x || usedToward ends vs es i (ends i).2 y
        then 1+(vs.map p).sum else 0

def nodePrice [Zero R] (anchors : List V) (p : V → R) (x r : V) :=
  if x=r then (if x ∈ anchors then 0 else p x) else 0

def winner [AddCommMonoid R] [One R] [LinearOrder R] (vs : List V) (es : List E)
    (anchors : List V) (w : E → R) (p : V → R) :=
  keyedSolve (built ends vs es anchors w p) (schedule ends es.length es) (nodePrice anchors p)

def chooseKeep (es : List E) (z : V → V) :=
  es.filter (fun i => decide (z (ends i).1 = z (ends i).2))

def reduce [AddCommMonoid R] [One R] [LinearOrder R] (vs : List V) (es : List E)
    (anchors : List V) (w : E → R) (p : V → R) :=
  chooseKeep ends es (winner ends vs es anchors w p)

def settle [AddCommMonoid R] [One R] [LinearOrder R] (vs : List V) (es : List E)
    (w : E → R) (p : V → R) :=
  reduce ends vs (keepForest ends vs es) [] w p

def swap [AddCommMonoid R] [One R] [LinearOrder R] (vs : List V) (es : List E)
    (anchors : List V) (offer : List E) (w : E → R) (p : V → R) :=
  let kept := reduce ends vs es anchors w p
  settle ends vs (kept ++ offer) w p

open Net.Anchored
variable [Fintype V] {vs anchors : List V} {p : V → ℚ} {x r : V}

theorem built_mem (hvs : ∀ v, v ∈ vs) :
    r ∈ (built g.ends vs es anchors g.cost p).allowed x ↔
      suitable g es.toFinset anchors.toFinset p x r := by
  simp only [built,List.mem_filter,hvs,true_and,Bool.and_eq_true,decide_eq_true_eq,
    reachable hvs,suitable,List.mem_toFinset]

theorem leaves_valid (hvs : ∀ v, v ∈ vs) :
    Valid (built g.ends vs es anchors g.cost p) :=
  ⟨hvs,fun _ => (built_mem hvs).mpr ⟨g.walk_self _ _,.inr le_rfl⟩⟩

omit [Fintype V] in
theorem unary_eq (anchors : List V) (p : V → ℚ) :
    nodePrice anchors p = Net.Anchored.fee anchors.toFinset p := by
  funext x r
  simp only [nodePrice,Net.Anchored.fee,share,List.mem_toFinset]

theorem used_iff (hvs : ∀ v, v ∈ vs) {i} (hi : i ∈ es.toFinset) :
    usedToward g.ends vs es i x r = true ↔ i ∈ g.path es.toFinset x r := by
  simp only [usedToward,Bool.not_eq_true',← Bool.not_eq_true,reachable hvs,removeAll_set,
    Net.in_path,hi,true_and]

theorem pair_eq (hvs : ∀ v, v ∈ vs) (hn : vs.Nodup) {i} (hi : i ∈ es.toFinset)
    (x y : V) :
    (built g.ends vs es anchors g.cost p).pairCost i x y =
      interaction g es.toFinset p i x y := by
  have h1 : vs.toFinset=univ := eq_univ_iff_forall.mpr (fun _ => List.mem_toFinset.mpr (hvs _))
  have ho : (vs.map p).sum=∑ x, p x := by
    rw [← h1,List.sum_toFinset _ hn]
  have h2 : (usedToward g.ends vs es i (g.ends i).1 x ||
      usedToward g.ends vs es i (g.ends i).2 y)=true ↔ obligated g es.toFinset i x y := by
    simp only [Bool.or_eq_true,used_iff hvs hi,obligated]
  simp only [built,interaction,penalty,ho]
  by_cases he : obligated g es.toFinset i x y
  · rw [ite_eq_left (h2.mpr he),ite_eq_left he]
  rw [ite_eq_right (mt h2.mp he),ite_eq_right he]

end R67.ForestDP
