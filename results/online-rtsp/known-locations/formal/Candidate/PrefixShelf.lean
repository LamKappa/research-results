import Candidate.DirectTable

namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}

variable {N M : Nat} {height : V → Rat} {j : Nat} {index : Option V}

abbrev Solver (V : Type) := List V → List (Plan V)
def Safe (P : Rules V) (rows : Solver V) := ∀ X, Sound P X (rows X)

def Supports (P : Rules V) (X : List V) (k N : Nat) (β : Rat) (rows : Solver V) :=
  ∀ {Y : List V}, Y ⊆ X → Y.Nodup → ∀ {p}, Legal P Y p →
    p.1.length ≤ k → slots Y p ≤ N →
    Simulates P Y p (β*work P.space p.1) (rows Y)

def throughCut (height : V → Rat) : Option V → V → Bool
  | none => fun _ => true
  | some x => side height x

def block (X : List V) (r : V → Rat) (u : Option V) := X.filter (throughCut r u)
def strip (Y : List V) (r : V → Rat) (v : V) := Y.filter (fun x => !side r v x)

theorem block_in : block X height index ⊆ X := List.filter_sublist.subset
theorem strip_in {v : V} : strip X height v ⊆ X := List.filter_sublist.subset

theorem nesting {v : V} (m : v ∈ block X height index) {y : V} (h : side height v y=true) :
    throughCut height index y=true := by
  have a := (List.mem_filter.mp m).2
  cases index with
  | none => rfl
  | some t =>
    have z : height v ≤ height t := of_decide_eq_true a
    exact decide_eq_true (Rat.le_trans (of_decide_eq_true h) z)

theorem block_first {v : V} (m : v ∈ block X height index) :
    (block X height index).filter (side height v)=block X height (some v) := by
  unfold block
  rw [List.filter_filter]
  apply List.filter_congr
  intro y _
  have z : side height v y=true → throughCut height index y=true := nesting m
  change (side height v y && throughCut height index y) = side height v y
  cases e : side height v y
  · rfl
  · rw [z e];rfl

theorem block_full (X : List V) (r : V → Rat) : block X r none=X :=
  List.filter_eq_self.mpr (fun _ _ => rfl)

theorem block_partition {v : V} (m : v ∈ block X height index) :
    (block X height (some v)++strip (block X height index) height v).Perm (block X height index) := by
  rw [←block_first m];exact List.filter_append_perm .. 

def fromEach (X : List V) (height : V → Rat) (sub : Solver V) (k q : Nat)
    (old : Option V → List (Plan V)) (i : Option V) : List (Plan V) :=
  let Y := block X height i
  sub Y++Y.flatMap (fun y => combine (k+2*q) (old (some y)) (sub (strip Y height y)))

variable {sub : Solver V}
theorem safe_each (s : Safe P sub)
    {old : Option V → List (Plan V)} (valid : ∀ j, Sound P (block X height j) (old j)) :
    Sound P (block X height index) (fromEach X height sub k q old index) := by
  intro t m
  rcases List.mem_append.mp m with p|p
  · exact s _ t p
  · obtain ⟨x,h,u⟩ := List.mem_flatMap.mp p
    exact sound_combine (valid _) (s _) (block_partition h) _ _ u

variable [DecidableEq V]

def levels (P : Rules V) (X : List V) (height : V → Rat)
    (sub : Solver V) (k q N M : Nat) : Nat → Option V → List (Plan V)
  | 0,i => table P (block X height i) (k+q) N M (sub (block X height i))
  | t+1,i => table P (block X height i) (k+q) N M
    (fromEach X height sub k q (levels P X height sub k q N M t) i)

theorem levels_safe (s : Safe P sub) (j : Nat) :
    ∀ i, Sound P (block X height i) (levels P X height sub k q N M j i) := by
  induction j with
  | zero => intro i;rw [levels];exact safe_table (s _)
  | succ t ih => intro i;rw [levels];exact safe_table (safe_each s ih)

theorem level_sizes {r : Plan V} (m : r ∈ levels P X height sub k q N M j index) :
    r.1.length ≤ k+q ∧ (placements r.1).length ≤ N := by
  cases j <;> rw [levels] at m <;> exact table_size m

theorem level_length :
    (levels P X height sub k q N M j index).length ≤
      (keys (block X height index) (k+q) N (room (block X height index) N M)).length := by
  cases j <;> rw [levels] <;> exact shelf_length ..

end OnlineRTSP.Route
