import Candidate.VertexWidth

namespace OnlineRTSP.Polytope
variable {I : Type} [DecidableEq I]

def axial (i : I) (a b : Int) : Plane I :=
  ⟨fun j => if j=i then a else 0,b⟩

def rectangle (l : List I) (B : Nat) :=
  l.flatMap (fun i => [axial i (-1) 0, axial i 1 B])

def boxed (l : List I) (B : Nat) (P : List (Plane I)) :=
  rectangle l B ++ P

theorem axial_normal (i : I) (a b : Int) :
    normal (axial i a b) = scale (a:Rat) (unit i) := by
  funext j
  simp only [normal,axial,scale,unit,withEntry,zero]
  split <;> grind

theorem axial_value {l : List I} (nd : l.Nodup) {i : I} (inside : i ∈ l)
    (a b : Int) (x : Vec I) : value l x (axial i a b)=(a:Rat)*x i := by
  rw [value,axial_normal,dot_swap,dot_scale,dot_swap,unit_dot nd inside]

omit [DecidableEq I] in
theorem concat_valid {l : List I} {P Q : List (Plane I)} {x : Vec I} :
    valid l (P++Q) x ↔ valid l P x ∧ valid l Q x := by
  simp only [valid,List.forall_mem_append]

theorem bounds_iff {l : List I} (nd : l.Nodup) (x : Vec I) (B : Nat) :
    valid l (rectangle l B) x ↔ ∀ i ∈ l, 0 ≤ x i ∧ x i ≤ B := by
  constructor
  · intro h i m
    have a := h (axial i (-1) 0) (List.mem_flatMap.mpr ⟨i,m,.head _⟩)
    have b := h (axial i 1 B) (List.mem_flatMap.mpr ⟨i,m,.tail _ (.head _)⟩)
    rw [axial_value nd m] at a b
    simp only [axial,Rat.intCast_zero,Rat.intCast_one,Rat.intCast_neg,Rat.intCast_natCast] at a b
    grind
  · intro h a m
    obtain ⟨i,v,t⟩ := List.mem_flatMap.mp m
    have c := h i v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl <;>
      rw [axial_value nd v] <;> simp only [axial,Rat.intCast_natCast] <;> grind

theorem rectangular {l : List I} (nd : l.Nodup) {x : Vec I} {B : Nat} {P : List (Plane I)} :
    valid l (boxed l B P) x ↔ (∀ i ∈ l, 0 ≤ x i ∧ x i ≤ B) ∧ valid l P x := by
  rw [boxed,concat_valid,bounds_iff nd]

theorem within_box {l : List I} (nd : l.Nodup) (B : Nat) (P : List (Plane I)) :
    bounded l (boxed l B P) (B:Rat) := by
  intro x h i m
  have ⟨a,b⟩ := (rectangular nd).mp h |>.1 i m
  unfold mag;grind

theorem small_box {l : List I} {P : List (Plane I)} {K : Nat}
    (h : modest l K P) (p : 0 < K) (B : Nat) :
    modest l K (boxed l B P) := by
  intro a m i t
  rcases List.mem_append.mp m with b|b
  · obtain ⟨j,_,r⟩ := List.mem_flatMap.mp b
    have q : 1 ≤ (K:Rat) := Rat.natCast_le_natCast.mpr (show 1 ≤ K from p)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl|rfl <;> simp only [normal,axial,mag] <;> split <;> grind
  · exact h a b i t

def Substantial (l : List I) (B : Nat) (P : List (Plane I)) :=
  ∃ x, valid l (boxed l B P) x

def shell (l : List I) (B : Nat) (P : List (Plane I)) (eps : Rat) (x : Vec I) :=
  (∀ i ∈ l, 0 ≤ x i ∧ x i ≤ (B:Rat)+eps) ∧
  ∀ a ∈ P, value l x a ≤ (a.limit:Rat)+eps

def lift (a : Plane I) : Plane (Option I) :=
  ⟨fun z => match z with | none => -1 | some i => a.normal i, a.limit⟩

def extended (l : List I) := none::l.map Option.some

def inflate (x : Vec I) (s : Rat) : Vec (Option I) :=
  fun i => match i with | none => s | some v => x v

def restrict (x : Vec (Option I)) := fun i => x (some i)
def limits (l : List I) (B : Nat) (P : List (Plane I)) :=
  boxed (extended l) (B+1) ((l.map fun i => lift (axial i 1 B)) ++ P.map lift)

omit [DecidableEq I] in
theorem extended_simple {l : List I} (nd : l.Nodup) :
    (extended l).Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨by simp, nodup_map_injective nd _ (fun _ _ h => Option.some.inj h)⟩

omit [DecidableEq I] in
theorem lifted_value (l : List I) (a : Plane I) (x : Vec (Option I)) :
    value (extended l) x (lift a)=value l (restrict x) a-x none := by
  rw [value,extended,dot_cons,dot,sum_map]
  change ((-1:Int):Rat)*x none + value l (restrict x) a=_
  grind

omit [DecidableEq I] in
theorem inflate_eq (x : Vec I) (s : Rat) : restrict (inflate x s)=x := rfl

end OnlineRTSP.Polytope
