import Candidate.GapTest
import Candidate.Stored
namespace OnlineRTSP.Polytope
open Network
variable {I : Type}

def tolerance (n K : Nat) := separationUnit n K / (2*((n:Rat)*K+1))

theorem tolerance_spec (n K : Nat) :
    0 < tolerance n K ∧ 2*tolerance n K*((n:Rat)*K+1) = separationUnit n K := by
  have h : 0 ≤ (n:Rat)*K := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have p : 0 < 2*((n:Rat)*K+1) := by grind
  have eq : tolerance n K*(2*((n:Rat)*K+1))=separationUnit n K :=
    Rat.div_mul_cancel (Rat.ne_of_gt p)
  have hi := (separation_range n K).1
  exact ⟨by rw [←Rat.mul_lt_mul_right p,eq];grind,by grind⟩

variable {l : List I} {B K : Nat} {P : List (Plane I)}

theorem thick_box [DecidableEq I] (nd : l.Nodup) (width : modest l K P)
    (original : Substantial l B P) :
    completeBox l (tolerance l.length K) (shell l B P (separationUnit l.length K)) := by
  obtain ⟨x,v⟩ := original
  obtain ⟨lo,val⟩ := (rectangular nd).mp v
  let n := l.length
  let r := tolerance n K
  let e := separationUnit n K
  have ⟨small,pay⟩ := tolerance_spec n K
  change 0 < r at small
  change 2*r*((n:Rat)*K+1)=e at pay
  have a := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (Rat.natCast_nonneg (a:=K))
  have b := Rat.mul_nonneg (Rat.le_of_lt small) a
  refine ⟨fun i => x i+r,?_⟩
  intro y near
  have d (i) (m : i ∈ l) : x i ≤ y i ∧ y i ≤ x i+2*r := by
    have p : mag (y i-(x i+r)) ≤ r := near i m
    unfold mag at p;grind
  constructor
  · intro i m
    have q := lo i m;have j:=d i m
    change 0 ≤ y i ∧ y i ≤ (B:Rat)+e
    grind
  · intro z m
    have v : ∀ i ∈ l, mag (diff y x i) ≤ 2*r :=
      fun i u => by have p := d i u;unfold mag diff;grind
    have p := coordinate_sum_bound v (normal z)
    have q := Rat.mul_le_mul_of_nonneg_right (sum_bound l (width z m)) (show 0 ≤ 2*r by grind)
    have c := mag_self (dot l (normal z) (diff y x))
    have u := Rat.le_trans (Rat.le_trans c p) q
    rw [dot_diff] at u
    have t := val _ m
    change value l y z-value l x z ≤ (n:Rat)*K*(2*r) at u
    change _ ≤ (z.limit:Rat)+e
    grind

def scanPlanes (l : List I) (P : List (Plane I)) (eps : Rat) (x : Vec I) :=
  P.find? (fun a => decide ((a.limit:Rat)+eps < value l x a))

def selects (l : List I) (P : List (Plane I)) (B : Nat) (eps : Rat)
    (sep : Vec I → Option (Plane I)) :=
  ∀ x, (∀ i ∈ l, 0 ≤ x i ∧ x i ≤ B+eps) →
    match sep x with
    | none => ∀ a ∈ P, value l x a ≤ (a.limit:Rat)+eps
    | some a => a ∈ P ∧ (a.limit:Rat)+eps < value l x a

theorem scan_right (l : List I) (P : List (Plane I)) (B : Nat) (eps : Rat) :
    selects l P B eps (scanPlanes l P eps) := by
  intro x _
  unfold scanPlanes
  cases f : P.find? _ with
  | none =>
    intro a m
    have h := List.find?_eq_none.mp f _ m
    exact Rat.not_lt.mp (fun y => h (decide_eq_true y))
  | some a => have h := List.find?_some f;exact ⟨List.mem_of_find?_eq_some f,of_decide_eq_true h⟩

variable [DecidableEq I]

def safeNormal (l : List I) (i : I) (a : Plane I) :=
  if 1 ≤ norm l (normal a) then normal a else unit i

def inquire (l : List I) (i : I) (B : Nat) (eps : Rat) (sep : Vec I → Option (Plane I)) (x : Vec I) :=
  match l.find? (fun v => decide (x v < 0)) with
  | some v => some (scale (-1) (unit v))
  | none =>
    match l.find? (fun v => decide ((B:Rat)+eps < x v)) with
    | some v => some (unit v)
    | none => (sep x).map (safeNormal l i)

omit [DecidableEq I] in
theorem no_normal {a : Plane I} (h : ¬1 ≤ norm l (normal a)) (x : Vec I) :
    value l x a=0 := by
  refine Eq.trans ?_ (all_zero l)
  apply sumOn_congr
  intro i m
  have u := norm_ge m (normal a)
  have b : -1 < a.normal i := by
    apply Rat.intCast_lt_intCast.mp
    unfold normal mag at u
    unfold normal at h
    rw [Rat.intCast_neg,Rat.intCast_one];grind
  have c : a.normal i < 1 := by
    apply Rat.intCast_lt_intCast.mp
    unfold normal mag at u
    unfold normal at h
    rw [Rat.intCast_one];grind
  rw [normal,show a.normal i=0 by omega,Rat.intCast_zero,Rat.zero_mul]

theorem unit_ge {i : I} (m : i ∈ l) : 1 ≤ norm l (unit i) := by
  have u := norm_ge m (unit i);rw [unit_at] at u
  exact Rat.le_trans (mag_self _) u

theorem safe_hit {i : I} (m : i ∈ l) {a : Plane I} {x : Vec I} {eps : Rat}
    (inSet : a ∈ P) (hit : (a.limit:Rat)+eps < value l x a) :
    supports l (shell l B P eps) (safeNormal l i a) x ∧ 1 ≤ norm l (safeNormal l i a) := by
  unfold safeNormal;split
  · rename_i high
    refine ⟨?_,high⟩
    intro y q
    rw [dot_diff]
    have z := q.2 a inSet
    unfold value at hit z;grind
  · rename_i low
    refine ⟨?_,unit_ge m⟩
    intro y q
    have z := q.2 a inSet
    rw [no_normal low] at hit z;grind

theorem check_shell (nd : l.Nodup) {i : I} (m : i ∈ l) {eps : Rat}
    {sep : Vec I → Option (Plane I)} (h : selects l P B eps sep) :
    Separates l (shell l B P eps) (inquire l i B eps sep) := by
  have from_none (x : Vec I)
      (n : l.find? (fun v => decide (x v < 0))=none)
      (u : l.find? (fun v => decide ((B:Rat)+eps < x v))=none) :
      ∀ j ∈ l, 0 ≤ x j ∧ x j ≤ B+eps := by
    intro j k
    exact ⟨Rat.not_lt.mp (fun e => List.find?_eq_none.mp n j k (decide_eq_true e)),
      Rat.not_lt.mp (fun e => List.find?_eq_none.mp u j k (decide_eq_true e))⟩
  constructor
  · intro x e
    unfold inquire at e
    split at e
    · contradiction
    rename_i n
    split at e
    · contradiction
    rename_i u
    have ok := from_none x n u
    have r := h x ok
    rw [Option.map_eq_none_iff.mp e] at r
    exact ⟨ok,r⟩
  · intro x v e
    unfold inquire at e
    split at e
    · rename_i j hit
      obtain rfl := Option.some.inj e
      have n := List.mem_of_find?_eq_some hit
      have p := List.find?_some hit
      have z : x j<0 := of_decide_eq_true p
      refine ⟨?_,?_⟩
      · intro y f
        rw [dot_swap,dot_scale,dot_swap,unit_dot nd n,diff]
        have l := (f.1 _ n).1;grind
      · have w := norm_ge n (scale (-1) (unit j))
        rw [scale,unit_at] at w;unfold mag at w;grind
    rename_i n
    split at e
    · rename_i j hit
      obtain rfl := Option.some.inj e
      have k := List.mem_of_find?_eq_some hit
      have p := List.find?_some hit
      have z : (B:Rat)+eps<x j := of_decide_eq_true p
      refine ⟨?_,unit_ge k⟩
      intro y f
      rw [unit_dot nd k,diff]
      have l := (f.1 _ k).2;grind
    rename_i u
    have got := h x (from_none x n u)
    obtain ⟨a,eq,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [eq] at got
    exact safe_hit m got.1 got.2

end OnlineRTSP.Polytope
