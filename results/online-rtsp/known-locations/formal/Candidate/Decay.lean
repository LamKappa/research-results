import Candidate.SavedBands
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}


structure Accuracy where
  K : Rat
  eps : Rat
  q : Nat
  nonneg : 0 ≤ K
  pos : 0 < eps
  wide : 0 < q
  afford : 4*K ≤ q*eps

def fixed (K eps : Rat) (h : 0 ≤ K) (p : 0 < eps) : Accuracy :=
  let q := (4*K/eps).ceil.toNat+1
  ⟨K,eps,q,h,p,Nat.zero_lt_succ _,by
    have j := Rat.intCast_le_intCast.mpr (show (4*K/eps).ceil ≤ (q:Int) by unfold q;omega)
    rw [Rat.intCast_natCast] at j
    have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.le_ceil (x:=4*K/eps)) j)
      (Rat.le_of_lt p)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at b;exact b⟩

namespace Accuracy
def decrement (a : Accuracy) := a.eps/a.q
def factor (a : Accuracy) (j : Nat) := max a.eps (2*a.K-(j:Rat)*a.decrement)
def rounds (a : Accuracy) := (2*a.K/a.decrement).ceil.toNat

theorem positive (a : Accuracy) : 0 < a.decrement ∧ a.q*a.decrement=a.eps := by
  have h := Rat.natCast_pos.mpr a.wide
  have z : (a.q:Rat)*a.decrement=a.eps := by
    rw [decrement,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt h)]
  have pos := a.pos
  exact ⟨(Rat.mul_lt_mul_left h).mp (by rw [Rat.mul_zero,z];exact pos),z⟩

theorem finishes (a : Accuracy) : a.factor a.rounds=a.eps := by
  have h := Rat.intCast_le_intCast.mpr (show (2*a.K/a.decrement).ceil ≤ (a.rounds:Int) by
    unfold rounds;omega)
  rw [Rat.intCast_natCast] at h
  have k := Rat.mul_le_mul_of_nonneg_right
    (Rat.le_trans (Rat.le_ceil (x:=2*a.K/a.decrement)) h) (Rat.le_of_lt a.positive.1)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt a.positive.1)] at k
  have := a.pos;unfold factor;grind

theorem base (a : Accuracy) : 2*a.K ≤ a.factor 0 := by
  simp only [factor,Rat.natCast_ofNat,Rat.zero_mul];grind

theorem floor (a : Accuracy) (j : Nat) : a.eps ≤ a.factor j := by
  unfold factor;grind

theorem bound (a : Accuracy) (j : Nat) : 0 ≤ a.factor j := by
  have := a.pos;have := a.floor j;grind

theorem next (a : Accuracy) (j : Nat) : a.factor j-a.decrement ≤ a.factor (j+1) := by
  have := a.positive.1
  rw [factor,factor,Rat.natCast_add,Rat.natCast_ofNat]
  grind

theorem save (a : Accuracy) (j : Nat) {D f u t : Rat}
    (pos : 0 ≤ f) (take : 0 ≤ t) (tot : t+u=f)
    (capture : (a.q:Rat)*D ≤ f+(a.q:Rat)*t) (large : a.eps*f < 2*a.K*D) :
    a.factor j*u ≤ a.factor (j+1)*f := by
  have dom : 2*f ≤ (a.q:Rat)*D := by
    have np := Rat.mul_nonneg (Rat.le_of_lt a.pos) pos
    have p : 0 ≤ D := by
      by_cases z : 0 ≤ D
      · exact z
      · have := Rat.mul_nonneg a.nonneg (by grind : 0 ≤ -D);grind
    have e := Rat.mul_le_mul_of_nonneg_right a.afford p
    apply Rat.le_of_mul_le_mul_left _ a.pos;grind
  have floor := Rat.mul_le_mul_of_nonneg_right (a.floor j) take
  have t1 := Rat.mul_le_mul_of_nonneg_right
    (show f ≤ (a.q:Rat)*t by grind) (Rat.le_of_lt a.positive.1)
  rw [Rat.mul_assoc,Rat.mul_comm t a.decrement,←Rat.mul_assoc (a.q:Rat),a.positive.2] at t1
  have l := Rat.mul_le_mul_of_nonneg_right (a.next j) pos
  rw [←tot] at t1 l ⊢;grind

end Accuracy

inductive SplitCase (a : Accuracy) (P : Rules V) (X : List V) (m : Nat) (w : Series V) : Prop where
  | easy (cost : 2*a.K*Geo.diameter P.space X ≤ a.factor m * work P.space w)
  | free (o y : V) (root : o ∈ X) (item : y ∈ X)
      (l : 0<(X.filter (side (P.space.d o) y)).length)
      (t : 0<(X.filter (fun v => !side (P.space.d o) y v)).length)
      (none : countCross (side (P.space.d o) y) w=0)
  | gains (j : Nat) (eq : m=j+1) (o : V) (root : o ∈ X) (keys : List V)
      (small : keys.length ≤ X.length) (sorted : OrderedCuts (P.space.d o) X w a.q keys)
      (cost : a.factor j*remaining P.space (P.space.d o) keys w ≤ a.factor m*work P.space w)

end OnlineRTSP.Route
