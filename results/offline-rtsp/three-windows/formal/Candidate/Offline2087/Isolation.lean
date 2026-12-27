import Candidate.Offline2087.Conflict
import Candidate.Offline2087.Perturb
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network

def SmallPoint (F : Nat) (t : Rat) :=
  ∃ m : Nat, 0<m ∧ m ≤ F ∧ ∃ u : Int, (m:Rat)*t=(u:Rat)

theorem small_gap {F : Nat} {x y : Rat} (a : SmallPoint F x) (b : SmallPoint F y) (p : x<y) :
    1 ≤ (F:Rat)*(F:Rat)*(y-x) := by
  obtain ⟨k,kp,kf,u,a⟩ := a
  obtain ⟨j,jp,jf,v,b⟩ := b
  have eq : (k:Rat)*j*(y-x) = (((k:Int)*v-(j:Int)*u:Int):Rat) := by
    rw [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,
      Rat.intCast_natCast,←a,←b];grind
  have h := Rat.mul_pos (Rat.mul_pos (Rat.natCast_pos.mpr kp) (Rat.natCast_pos.mpr jp))
    (show 0<y-x by grind)
  rw [eq] at h
  have n := Rat.intCast_pos.mp h
  have l := Rat.intCast_le_intCast.mpr (show (1:Int) ≤ (k:Int)*v-(j:Int)*u by omega)
  rw [Rat.intCast_one,←eq] at l
  have t := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul kf jf)
  rw [Rat.natCast_mul,Rat.natCast_mul] at t
  exact Rat.le_trans l (Rat.mul_le_mul_of_nonneg_right t (by grind))

theorem at_most_one {F : Nat} {lo hi : Rat} (gap : (F:Rat)*F*(hi-lo)<1)
    {x y : Rat} (a : SmallPoint F x) (b : SmallPoint F y)
    (m : lo ≤ x ∧ x ≤ hi) (n : lo ≤ y ∧ y ≤ hi) : x=y := by
  have c (u v : Rat) (r : lo ≤ u) (s : v ≤ hi) : (F:Rat)*F*(v-u)<1 := by
    have t := Rat.mul_le_mul_of_nonneg_left (show v-u ≤ hi-lo by grind)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=F)) (Rat.natCast_nonneg (a:=F)))
    grind
  by_cases t : x<y
  · have := small_gap a b t;have := c x y m.1 n.2;grind
  · by_cases h : y<x
    · have := small_gap b a h;have := c y x n.1 m.2;grind
    · grind

variable {E : Type} {l : List E} {c : E → Rat} {B D : Nat}
def ExactAt (l : List E) (c : E → Rat) (D : Nat) :=
  ∀ e ∈ l, ∃ z : Int, (D:Rat)*c e=(z:Rat)

theorem integer_bill (e : ExactAt l c D) (u : E → Int) :
    ∃ z : Int, (D:Rat)*dot l u c=(z:Rat) := by
  induction l with
  | nil => exact ⟨0,by change (D:Rat)*0= (↑(0:Int):Rat);rw [Rat.intCast_zero,Rat.mul_zero]⟩
  | cons x l ih =>
    obtain ⟨m,a⟩ := e x (.head _)
    obtain ⟨t,b⟩ := ih (fun v h => e v (.tail _ h))
    refine ⟨u x*m+t,?_⟩
    change (D:Rat)*((u x:Rat)*c x+dot l u c)=_
    rw [Rat.intCast_add,Rat.intCast_mul,←a,←b];grind

theorem critical_denominator (e : ExactAt l c D) (pos : 0<D)
    {f : Line E} (bound : f.Short B) {x : Rat}
    (h : f.eval l c x=0) (slope : f.a ≠ 0) : SmallPoint (D*B) x := by
  obtain ⟨m,t⟩ := integer_bill e f.u
  have q : (D:Rat)*f.a*x = -(m:Rat) := by
    rw [←t]
    unfold Line.eval at h
    have := congrArg (fun v => (D:Rat)*v) h
    grind
  refine ⟨D*f.a.natAbs,Nat.mul_pos pos (by omega),Nat.mul_le_mul_left D bound.1,?_⟩
  rw [Rat.natCast_mul,←Rat.intCast_natCast f.a.natAbs]
  by_cases n : 0 ≤ f.a
  · refine ⟨-m,?_⟩
    rw [show (f.a.natAbs:Int)=f.a by omega,Rat.intCast_neg]
    exact q
  · refine ⟨m,?_⟩
    rw [show (f.a.natAbs:Int) = -f.a by omega,Rat.intCast_neg];grind

theorem linear_between {f : Line E} {s t x : Rat} :
    f.eval l c x*(t-s) = f.eval l c s*(t-x)+f.eval l c t*(x-s) := by
  unfold Line.eval;grind

theorem crosses_root {f : Line E} {s t : Rat}
    (k : s<t) (p : f.eval l c s < 0) (q : 0 ≤ f.eval l c t) :
    ∃ x, s<x ∧ x≤t ∧ f.eval l c x=0 ∧ f.a ≠ 0 := by
  have a : 0 < (f.a:Rat) := by
    by_cases e : 0 < (f.a:Rat)
    · exact e
    · have h := Rat.mul_nonneg (show 0 ≤ -(f.a:Rat) by grind) (show 0 ≤ t-s by grind)
      unfold Line.eval at *;grind
  let x := -dot l f.u c/(f.a:Rat)
  have z : x*(f.a:Rat) = -dot l f.u c := Rat.div_mul_cancel (Rat.ne_of_gt a)
  refine ⟨x,?_,?_,?_,by have := Rat.intCast_pos.mp a;omega⟩
  · apply (Rat.mul_lt_mul_right a).mp
    rw [z];unfold Line.eval at p;grind
  · apply Rat.le_of_mul_le_mul_right _ a
    rw [z];unfold Line.eval at q;grind
  · unfold Line.eval;grind

end Offline2087.Growth
