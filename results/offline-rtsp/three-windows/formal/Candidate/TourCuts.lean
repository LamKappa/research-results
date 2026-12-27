import Candidate.ImplicitValue
import Candidate.StoredTSP

namespace OnlineRTSP.Price
open Network Join Polytope

variable {V : Type}
def cutRow (c : Mask V) : Plane (Edge V) :=
  ⟨fun e => if c e.1=c e.2 then 0 else -1,-2⟩

def undirected (V : Type) : Instance V (Edge V) := ⟨id,[]⟩

theorem cut_formula (l : Graph V) (x : Vec (Edge V)) (c : Mask V) :
    value l x (cutRow c)= -boundary l x c := by
  have n (e : Edge V) :
      normal (cutRow c) e * x e = (-1)*edgeCut c e (x e) := by
    simp only [normal,cutRow,edgeCut];split <;> grind
  rw [value,dot,sumOn_congr _ (fun i _ => n i),sum_left]
  unfold boundary;grind

theorem capacity_same (l : Graph V) (x : Vec (Edge V)) (c : Mask V) :
    Cut.cost (undirected V) l x c = boundary l x c := by
  apply sumOn_congr
  intro e _
  simp only [chooseOn,undirected,cross,id_eq,edgeCut]
  grind

variable [DecidableEq V] (pool vs : List V)

def planes :=
  ((allMasks pool).filter (fun c => (vs.any c && vs.any (neg c)))).map cutRow

omit [DecidableEq V] in
theorem split_bool (c : Mask V) : (vs.any c && vs.any (neg c))=true ↔ Cut.splits vs c := by
  simp [List.any_eq_true,Cut.splits,neg]

theorem planes_spec (all : ∀ i, i ∈ pool) (a : Plane (Edge V)) :
    a ∈ planes pool vs ↔ ∃ c, Cut.splits vs c ∧ cutRow c=a := by
  constructor
  · intro m
    obtain ⟨c,p,e⟩ := List.mem_map.mp m
    exact ⟨c,(split_bool _ _).mp (List.mem_filter.mp p).2,e⟩
  · rintro ⟨c,h,rfl⟩
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨mask_universe all c,(split_bool _ _).mpr h⟩,rfl⟩

theorem planes_modest : modest (complete vs) 1 (planes pool vs) := by
  intro a m e _
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  simp only [normal,cutRow,Polytope.mag]
  split <;> grind

def violating (vs : List V) (eps : Rat) (x : Vec (Edge V)) (pick : Cut.Finder V) :=
  match vs with
  | [] => none
  | [_] => none
  | i::j::l =>
    let z := Cut.pivot (Cut.cost (undirected V) (complete vs) x) pick i j l
    let c := pick i z
    if boundary (complete vs) x c < 2-eps then some (cutRow c) else none

def minCutRule : SelectRule (Edge V) :=
  fun eps x => violating vs eps x (Stored.mincut pool (complete vs) (undirected V) x)

omit [DecidableEq V] in
theorem too_short {xs : List V} (n : xs.length < 2) {c : Mask V}
    (split : Cut.splits xs c) : False := by
  obtain ⟨⟨i,m,p⟩,j,k,q⟩ := split
  cases xs with
  | nil => contradiction
  | cons a l =>
    rw [List.length_cons] at n
    have t : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l;simp only [List.mem_singleton] at m k;grind

theorem separates (all : ∀ i, i ∈ pool) (d : vs.Nodup) :
    CorrectRule (complete vs) (planes pool vs) 2 (minCutRule pool vs) := by
  intro eps _ x h
  let pick := Stored.mincut pool (complete vs) (undirected V) x
  let w := Cut.cost (undirected V) (complete vs) x
  have ok : Cut.Finds w pick := by
    unfold pick
    rw [Stored.mincut_eq pool _ _ all]
    exact Flow.rational_finder all _ (fun _ m => (h _ m).1)
  have eq (c) : w c=boundary (complete vs) x c := capacity_same .. 
  have enough (u : ∀ c, Cut.splits vs c → 2-eps ≤ w c) :
      ∀ b ∈ planes pool vs, value (complete vs) x b ≤ (b.limit:Rat)+eps := by
    intro b m
    obtain ⟨c,k,rfl⟩ := (planes_spec pool vs all _).mp m
    have a := u c k
    rw [eq] at a
    rw [cut_formula]
    change _ ≤ ((-2:Int):Rat)+eps
    grind
  rw [show minCutRule pool vs eps x=violating vs eps x pick from rfl]
  have sym : Cut.Symmetric w := Cut.symmetric_cost _ _ _ 
  cases vs with
  | nil => exact enough (fun _ b => False.elim (too_short (by simp) b))
  | cons a l =>
    cases l with
    | nil => exact enough (fun _ b => False.elim (too_short (by simp) b))
    | cons b l =>
      have ⟨_,_,_,best⟩ := Cut.minimum_split sym ok d
      let c := pick a (Cut.pivot w pick a b l)
      by_cases good : boundary (complete (a::b::l)) x c < 2-eps
      · have m : cutRow c ∈ planes pool (a::b::l) :=
          (planes_spec _ _ all _).mpr ⟨_,best.1,rfl⟩
        simp only [violating]
        rw [ite_eq_left good]
        refine ⟨m,?_⟩
        change ((-2:Int):Rat)+eps < value _ _ (cutRow c)
        rw [cut_formula];grind
      · simp only [violating]
        rw [ite_eq_right good]
        apply enough
        intro f u
        have y : 2-eps ≤ w c := by rw [eq];grind
        exact Rat.le_trans y (best.2 f u)

end OnlineRTSP.Price
