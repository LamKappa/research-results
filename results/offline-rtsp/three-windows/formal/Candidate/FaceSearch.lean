import Candidate.RecoverNumber
import Candidate.JoinDecision

namespace OnlineRTSP.Polytope
open Network Join

variable {I : Type}
def result (l : List I) (w : I → Nat) (x : Vec I) := dot l (cents w) x
def priceRow (w : I → Nat) (d numerator : Nat) : Plane I :=
  ⟨fun i => ((d*w i:Nat):Int),numerator⟩

def objectiveBound (l : List I) (B : Nat) (w : I → Nat) := totalBits w l*B
def restricted (P : List (Plane I)) (w : I → Nat) (D j : Nat) :=
  face (priceRow w (grid D) j) P

def basic (l : List I) (P : List (Plane I)) (D : Nat) :=
  ∀ y, valid l P y → isolated l P y → clears l y D

def rowSize (l : List I) (K : Nat) (w : I → Nat) (d : Nat) := K+d*totalBits w l

theorem row_coefficients (w : I → Nat) (d q : Nat) :
    normal (priceRow w d q) = scale (d:Rat) (cents w) := by
  funext i
  simp only [normal,priceRow,scale,cents,Rat.intCast_natCast,Rat.natCast_mul]

theorem row_value (l : List I) (w : I → Nat) (x : Vec I) (d q : Nat) :
    value l x (priceRow w d q) = (d:Rat)*result l w x := by
  rw [value,row_coefficients,dot_swap,dot_scale,dot_swap,result]

variable {l : List I} {P : List (Plane I)} {x : Vec I} {B K D j : Nat}

theorem modest_increase {K' : Nat} (width : modest l K P) (more : K ≤ K') :
    modest l K' P := fun _ m _ u => Rat.le_trans (width _ m _ u) (Rat.natCast_le_natCast.mpr more)

theorem row_bounded (w : I → Nat) (d q : Nat) (width : modest l K P) :
    modest l (rowSize l K w d) (face (priceRow w d q) P) := by
  intro a m i u
  rcases List.mem_cons.mp m with rfl|m
  · have p := Rat.natCast_le_natCast.mpr
      (Nat.le_trans (Nat.mul_le_mul_left d (totalBits_dominates w u))
        (Nat.le_add_left _ K))
    have lo := Rat.natCast_nonneg (a:=d*w i)
    unfold normal priceRow mag rowSize
    simp only [Rat.intCast_natCast]
    grind
  · exact modest_increase width (Nat.le_add_right ..) a m i u

theorem cost_rep (w : I → Nat) (x : Vec I) {d : Nat}
    (intact : ∀ i ∈ l, ∃ t : Int, (d:Rat)*x i=(t:Rat)) :
    ∃ z : Int, result l w x*(d:Rat) = (z:Rat) := by
  have p : lattice l (cents w) := fun i _ => ⟨(w i:Int),rfl⟩
  have q : lattice l (scale (d:Rat) x) := intact
  obtain ⟨z,e⟩ := lattice_dot p q
  rw [dot_scale] at e
  exact ⟨z,by rw [result,Rat.mul_comm,e]⟩

variable [DecidableEq I]

theorem restriction_iff (l : List I) (B : Nat) (w : I → Nat) (P : List (Plane I))
    (x : Vec I) (D j : Nat) :
    valid l (boxed l B (restricted P w D j)) x ↔ valid l (boxed l B P) x ∧
      (grid D:Rat)*result l w x ≤ j := by
  rw [restricted,last_face,row_value]
  simp only [priceRow,Rat.intCast_natCast]

theorem objective_box (nd : l.Nodup) (w : I → Nat) (h : valid l (boxed l B P) x) :
    0 ≤ result l w x ∧ result l w x ≤ (objectiveBound l B w:Rat) := by
  have e := (rectangular nd).mp h |>.1
  constructor
  · exact nn_sum (fun i m => Rat.mul_nonneg (cents_nn w i) (e i m).1)
  · rw [objectiveBound,Rat.natCast_mul,←cost_count,←sum_scale]
    exact sumOn_mono _ (fun i m => Rat.mul_le_mul_of_nonneg_left (e i m).2 (cents_nn _ i))

theorem vertex_number (nd : l.Nodup) (w : I → Nat)
    (width : basic l (boxed l B P) D) (h : valid l (boxed l B P) x)
    (p : isolated l (boxed l B P) x) :
    ∃ u v : Nat, 0 < v ∧ v ≤ D ∧ result l w x*v=u ∧ u ≤ objectiveBound l B w*D := by
  obtain ⟨a,b⟩ := objective_box nd w h
  obtain ⟨d,v,m,e⟩ := width x h p
  obtain ⟨z,n⟩ := cost_rep w x e
  have lo := Rat.mul_nonneg a (Rat.natCast_nonneg (a:=d))
  rw [n] at lo
  have eq := Int.toNat_of_nonneg (Rat.intCast_nonneg.mp lo)
  have hi := px a b (Rat.natCast_nonneg (a:=d)) (Rat.natCast_le_natCast.mpr m)
  rw [n,←Rat.natCast_mul] at hi
  exact ⟨z.toNat,d,v,m,by rw [n,←Rat.intCast_natCast,eq],
    Rat.natCast_le_natCast.mp (by rwa [←Rat.intCast_natCast,eq])⟩

def searchPlane (pool l : List I) (i : I) (B K D : Nat) (P : List (Plane I))
    (w : I → Nat) (j : Nat) :=
  check pool l i B (rowSize l K w (grid D)) (restricted P w D j)

theorem probe_iff {pool : List I} (all : ∀ i, i ∈ pool) (nd : l.Nodup) {i : I} (m : i ∈ l)
    (width : modest l K P) (pos : 0 < K) (w : I → Nat) (D j B : Nat) :
    searchPlane pool l i B K D P w j=true ↔
      ∃ x, valid l (boxed l B P) x ∧ (grid D:Rat)*result l w x ≤ j := by
  have um : modest l (rowSize l K w (grid D)) (restricted P w D j) := row_bounded w _ _ width
  rw [searchPlane,check_iff all nd m um (by unfold rowSize;omega)]
  simp only [Substantial,restriction_iff]

end OnlineRTSP.Polytope
