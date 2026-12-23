import Candidate.BoxCode
namespace OnlineRTSP.Polytope
open Network

variable {I : Type}

def modest (l : List I) (K : Nat) (P : List (Plane I)) :=
  ∀ a ∈ P, ∀ i ∈ l, mag (normal a i) ≤ (K:Rat)

def gridBound (n K : Nat) := (n*K+1)^n
def clears (l : List I) (z : Vec I) (D : Nat) :=
  ∃ d : Nat, 0 < d ∧ d ≤ D ∧ ∀ i ∈ l, ∃ t : Int, (d:Rat)*z i=(t:Rat)

def lattice (l : List I) (x : Vec I) := ∀ i ∈ l, ∃ u : Int, x i=(u:Rat)

theorem lattice_dot {l : List I} {x y : Vec I} (a : lattice l x) (b : lattice l y) :
    ∃ u : Int, dot l x y=(u:Rat) := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons i l ih =>
    obtain ⟨v,h⟩ := a i (.head _)
    obtain ⟨w,k⟩ := b i (.head _)
    obtain ⟨u,m⟩ := ih (fun j e => a j (.tail _ e)) (fun j e => b j (.tail _ e))
    exact ⟨v*w+u,by rw [dot_cons,h,k,m,Rat.intCast_add,Rat.intCast_mul]⟩

theorem plane_integral (a : Plane I) (l : List I) {x : Vec I}
    (h : lattice l x) : ∃ u : Int, value l x a=(u:Rat) :=
  lattice_dot (x:=normal a) (fun i _ => ⟨a.normal i,rfl⟩) h

theorem sum_bound (l : List I) {z : Vec I} {K : Rat} (h : ∀ i ∈ l, mag (z i) ≤ K) :
    norm l z ≤ l.length*K := by
  have t := sumOn_mono _ h
  rw [sumOn_constant] at t;exact t

theorem forced_zero {x : Rat} {b : Nat} (p : 0 < b)
    (k : mag (x*b) < b) (i : ∃ a : Int, x=(a:Rat)) : x=0 := by
  obtain ⟨a,rfl⟩ := i
  have pb := Rat.natCast_pos.mpr p
  have v : (-1:Rat)*(b:Rat) < (a:Rat)*b ∧ (a:Rat)*b < (1:Rat)*b := by
    unfold mag at k;grind
  have lo := (Rat.mul_lt_mul_right pb).mp v.1
  have hi := (Rat.mul_lt_mul_right pb).mp v.2
  have l : (-1:Int)<a := Rat.intCast_lt_intCast.mp (by simpa using lo)
  have h : a<1 := Rat.intCast_lt_intCast.mp hi
  rw [show a=0 by omega];rfl

def remPart (x : Vec I) (j : Nat) : Vec I := fun v => frac ((j:Rat)*x v)
def intPart (x : Vec I) (j : Nat) : Vec I := fun v => (((j:Rat)*x v).floor:Rat)

theorem remainder_split (x : Vec I) (j : Nat) :
    remPart x j = diff (scale (j:Rat) x) (intPart x j) := rfl

theorem tight_lattice (l : List I) (x : Vec I) (a : Plane I)
    (tight : value l x a=(a.limit:Rat)) (j : Nat) :
    ∃ w : Int, value l (remPart x j) a=(w:Rat) := by
  obtain ⟨u,h⟩ := plane_integral a l (x:=intPart x j) (fun i _ => ⟨_,rfl⟩)
  refine ⟨(j:Int)*a.limit-u,?_⟩
  unfold value at *
  rw [remainder_split,dot_diff,dot_scale,tight,h,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]

theorem alias_horizontal {l : List I} {x : Vec I} {K i j : Nat} {P : List (Plane I)}
    (size : modest l K P)
    (small : ∀ v ∈ l, mag ((frac ((j:Rat)*x v)-frac ((i:Rat)*x v))*(l.length*K+1:Nat)) ≤ 1) :
    horizontal l P x (diff (remPart x j) (remPart x i)) := by
  let b := l.length*K+1
  let d := diff (remPart x j) (remPart x i)
  intro a m t
  have e := sum_bound l (size a m)
  have s : ∀ v ∈ l, mag (scale (b:Rat) d v) ≤ 1 :=
    fun v mv => by rw [scale,Rat.mul_comm];exact small v mv
  have u := coordinate_sum_bound s (normal a)
  rw [dot_scale,Rat.mul_one,Rat.mul_comm] at u
  apply forced_zero (b:=b) (by unfold b;omega)
  · apply Rat.lt_of_le_of_ne _ _
    · exact Rat.le_trans u (Rat.le_trans e (by
        unfold b;rw [Rat.natCast_add,Rat.natCast_mul];grind))
    · have ne : (l.length:Rat)*(K:Rat) < (b:Rat) := by
        unfold b;rw [Rat.natCast_add,Rat.natCast_mul];grind
      change mag (dot l (normal a) d*b) ≠ _
      grind
  · obtain ⟨g,q⟩ := tight_lattice l x a t j
    obtain ⟨z,r⟩ := tight_lattice l x a t i
    refine ⟨g-z,?_⟩
    unfold value at *
    rw [dot_diff,q,r,Rat.intCast_sub]

theorem basic_denominator {l : List I} {P : List (Plane I)} {x : Vec I} {K : Nat}
    (size : modest l K P) (vertex : isolated l P x) : clears l x (gridBound l.length K) := by
  obtain ⟨i,j,h,b,q⟩ := box_collision x l (Nat.zero_lt_succ (l.length*K))
  have zero := vertex _ (alias_horizontal size q)
  refine ⟨j-i,by omega,Nat.le_trans (Nat.sub_le _ _) b,?_⟩
  intro v m
  have e := zero v m
  refine ⟨((j:Rat)*x v).floor-((i:Rat)*x v).floor,?_⟩
  have shift : ((j-i:Nat):Rat) = (j:Rat)-(i:Rat) := by
    have t := congrArg (fun z : Nat => (z:Rat)) (Nat.sub_add_cancel (Nat.le_of_lt h))
    rw [Rat.natCast_add] at t;grind
  rw [shift,Rat.intCast_sub]
  unfold diff remPart frac at e
  grind

end OnlineRTSP.Polytope
