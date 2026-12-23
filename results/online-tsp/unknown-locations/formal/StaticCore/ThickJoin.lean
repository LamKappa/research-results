import StaticCore.IntegralJoin
import StaticCore.WeakLP

namespace OnlineRTSP.Join
open Network Polytope
variable {V E : Type}

def cents (w : E → Nat) : E → Rat := fun i => (w i:Rat)
def expense (l : List E) (w : E → Nat) (f : Mask E) := totalBits w (l.filter f)

def BoundedJoin (p : Instance V E) (l : List E) (w : E → Nat) (B : Nat) :=
  ∃ f : Mask E, Solves p l f ∧ expense l w f ≤ B

def Room (p : Instance V E) (l : List E) (w : E → Nat) (B : Nat) (x : Vec E) :=
  Feasible p l x ∧ (∀ i ∈ l, x i ≤ 2) ∧ weight l x (cents w) ≤ (B:Rat)+1/2

def radius (l : List E) (w : E → Nat) := 1 / (8*(1+sumOn l (cents w)))

theorem cents_nn (w : E → Nat) (i : E) : 0 ≤ cents w i := Rat.natCast_nonneg

theorem cost_count (l : List E) (w : E → Nat) :
    sumOn l (cents w)=(totalBits w l:Rat) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (w i:Rat)+sumOn l (cents w)=((w i+totalBits w l:Nat):Rat)
    rw [ih,Rat.natCast_add]

theorem expenses (l : List E) (w : E → Nat) (f : Mask E) :
    bill l f (cents w)=(expense l w f:Rat) := by rw [←sum_mask,cost_count,expense]

theorem radius_limits (l : List E) (w : E → Nat) :
    0 < radius l w ∧ radius l w ≤ 1/8 ∧ 3*radius l w*sumOn l (cents w) ≤ 1/2 := by
  have k := nn_sum (l:=l) (fun i _ => cents_nn w i)
  have pos : 0 < 8*(1+sumOn l (cents w)) := by grind
  have t : radius l w * (8*(1+sumOn l (cents w)))=1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have x : 0 < radius l w := by rw [←Rat.mul_lt_mul_right pos,t];grind
  have a := Rat.mul_nonneg (Rat.le_of_lt x) k
  grind

theorem sum_add_left (l : List E) (f : Mask E) (w x : Vec E) (r : Rat)
    (nn : ∀ i ∈ l, 0 ≤ w i) (h : ∀ i ∈ l, x i ≤ (if f i then 1 else 0)+3*r) :
    weight l x w ≤ bill l f w + 3*r*sumOn l w := by
  rw [weight,bill,←sum_left,←sumOn_add]
  apply sumOn_mono;intro i m
  have v := Rat.mul_le_mul_of_nonneg_right (h i m) (nn i m)
  unfold chooseOn;split at v <;> grind

variable {p : Instance V E} {l : List E} {w : E → Nat} {B : Nat}

theorem room_thick (afford : BoundedJoin p l w B) :
    completeBox l (radius l w) (Room p l w B) := by
  obtain ⟨f,t,paid⟩ := afford
  let point := fun i => if f i then (1:Rat) else 0
  let r := radius l w
  have ⟨pos,small,limit⟩ := radius_limits l w
  refine ⟨fun i => point i+2*r,?_⟩
  intro y close
  have localRange (i) (m : i ∈ l) : point i ≤ y i ∧ y i ≤ point i+3*r := by
    have e := close i m
    change Polytope.mag (y i-(point i+2*r)) ≤ r at e
    unfold Polytope.mag at e
    change 0 < r at pos
    grind
  have nn (i) (m : i ∈ l) : 0 ≤ y i := by
    have k := (localRange i m).1;unfold point at k;grind
  refine ⟨⟨nn,?_⟩,?_,?_⟩
  · intro c k
    have z := t c
    rw [k] at z
    obtain ⟨i,m,hit⟩ := toggle_witness z
    obtain ⟨head,moves⟩ := Bool.and_eq_true_iff.mp hit
    have a := (localRange i m).1
    rw [show point i=1 by simp [point,head]] at a
    exact Rat.le_trans a (mask_element nn m moves)
  · intro i m
    have h := (localRange i m).2
    change r ≤ 1/8 at small
    unfold point at h;grind
  · have s := sum_add_left l f (cents w) y r (fun _ _ => Rat.natCast_nonneg)
        (fun i m => (localRange i m).2)
    rw [expenses] at s
    have z := Rat.natCast_le_natCast.mpr paid
    unfold r at s;grind

theorem room_outer {x : Vec E} (h : Room p l w B x) :
    ∀ i ∈ l, Polytope.mag (x i) ≤ 2 := by
  intro i m;have a := h.1.nn i m;have b := h.2.1 i m
  unfold Polytope.mag;grind

theorem room_int [DecidableEq E] [DecidableEq V]
    {vs : List V} (full : ∀ i, i ∈ vs) (clean : vs.Nodup) (nd : l.Nodup)
    {x : Vec E} (h : Room p l w B x) : BoundedJoin p l w B := by
  obtain ⟨f,m,u⟩ := odd_cut_integral full clean l p x (cents w) nd h.1 (fun i _ => cents_nn w i)
  rw [expenses] at u
  have ul := h.2.2
  by_cases b : expense l w f ≤ B
  · exact ⟨f,m,b⟩
  · have a := Rat.natCast_le_natCast.mpr (show B+1 ≤ expense l w f by omega)
    rw [Rat.natCast_add] at a;grind

end OnlineRTSP.Join
