import Candidate.Decider
namespace OnlineRTSP.Polytope

/-- The simplest rational in a nonempty positive closed interval.
    Fuel is explicit, so the implementation never invokes minimization over
    an unknown denominator. Both arguments may share integer boundaries. -/
def simplest : Nat → Rat → Rat → Rat
  | 0,a,_ => a
  | n+1,a,b =>
    if (a.ceil:Rat) ≤ b then (a.ceil:Rat)
    else (a.floor:Rat) + 1 / simplest n (1/(b-a.floor)) (1/(a-a.floor))

def Witness (a b x : Rat) (u v : Nat) := a ≤ x ∧ x ≤ b ∧ 0 < v ∧ x*(v:Rat)=u

theorem inverse_decreases {a b : Rat} (p : 0 < a) (h : a ≤ b) :
    1/b ≤ 1/a := by
  have d : 0 < b := by grind
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  have m := Rat.mul_le_mul_of_nonneg_left h (nonnegative_ratio (by grind : (0:Rat) ≤ 1) d)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt d)] at m

theorem near_integer {a b : Rat} (p : 1 ≤ a) (e : ¬ (a.ceil:Rat) ≤ b) (le : a ≤ b) :
    1 ≤ a.floor ∧ (a.floor:Rat) < a ∧ b < (a.floor:Rat)+1 := by
  have h := Rat.le_ceil (x:=a)
  have t := Rat.lt_floor_add_one a
  have q : a.ceil ≤ a.floor+1 := Rat.ceil_le_iff.mpr (Rat.le_of_lt t)
  have f := Rat.intCast_le_intCast.mpr q
  rw [Rat.intCast_add] at f
  refine ⟨Rat.le_floor_iff.mpr p,?_,by grind⟩
  have nz : ¬ a ≤ (a.floor:Rat) := fun m => e (Rat.le_trans
    (Rat.intCast_le_intCast.mpr (Rat.ceil_le_iff.mpr m)) (Rat.le_trans (Rat.floor_le _) le))
  grind

theorem fractional_numerators {a b x : Rat} {u v : Nat}
    (p : 1 ≤ a) (h : Witness a b x u v) (e : ¬(a.ceil:Rat) ≤ b) :
    ∃ r : Nat, Witness (1/(b-a.floor)) (1/(a-a.floor)) (1/(x-a.floor)) v r ∧
      1 ≤ 1/(b-a.floor) ∧ r < v ∧ u=a.floor.toNat*v+r := by
  obtain ⟨lo,hi,vp,num⟩ := h
  obtain ⟨n,l,bh⟩ := near_integer p e (Rat.le_trans lo hi)
  let j := a.floor.toNat
  have q : (j:Rat)=(a.floor:Rat) := by unfold j;rw [←Rat.intCast_natCast,Int.toNat_of_nonneg (by omega)]
  have w := Rat.natCast_pos.mpr vp
  have lv := Rat.mul_lt_mul_of_pos_right (show (j:Rat)<x by grind) w
  rw [num,←Rat.natCast_mul] at lv
  have nv := Rat.natCast_lt_natCast.mp lv
  have high := Rat.mul_lt_mul_of_pos_right (show x < (j:Rat)+1 by grind) w
  rw [num,Rat.add_mul,Rat.one_mul,←Rat.natCast_mul,←Rat.natCast_add] at high
  have nv' := Rat.natCast_lt_natCast.mp high
  let r := u-j*v
  have invariant : u=j*v+r := by unfold r;omega
  have cp := congrArg (fun a : Nat => (a:Rat)) invariant
  simp only [Rat.natCast_mul,Rat.natCast_add,q] at cp
  have eq : (r:Rat)=(x-a.floor)*v := by grind
  have z : 0 < x-(a.floor:Rat) := by grind
  have y : 0 < b-(a.floor:Rat) := by grind
  have t : 0 < a-(a.floor:Rat) := by grind
  refine ⟨r,⟨inverse_decreases z (by grind),inverse_decreases t (by grind),
    by unfold r;omega,?_⟩,?_,by unfold r;omega,invariant⟩
  · rw [eq,←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt z),Rat.one_mul]
  · apply Rat.le_of_mul_le_mul_right _ y
    rw [Rat.div_mul_cancel (Rat.ne_of_gt y)];grind

theorem inflate_witness {a b : Rat} (p : 1 ≤ a) (le : a ≤ b) (e : ¬(a.ceil:Rat) ≤ b)
    {u v : Nat} {x : Rat} (w : Witness (1/(b-a.floor)) (1/(a-a.floor)) x u v) :
    Witness a b (a.floor+1/x) (a.floor.toNat*u+v) u := by
  obtain ⟨n,l,bh⟩ := near_integer p e le
  obtain ⟨lo,hi,vp,num⟩ := w
  have y : 0 < b-(a.floor:Rat) := by grind
  have t : 0 < a-(a.floor:Rat) := by grind
  have nn : 0 < 1/(b-a.floor) := by rw [←Rat.mul_lt_mul_right y,Rat.div_mul_cancel (Rat.ne_of_gt y)];grind
  have pos : 0 < x := by grind
  have co := Rat.mul_pos pos (Rat.natCast_pos.mpr vp)
  rw [num] at co
  have low := Rat.mul_le_mul_of_nonneg_right hi (Rat.le_of_lt t)
  have up := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt y)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt t)] at low
  rw [Rat.div_mul_cancel (Rat.ne_of_gt y)] at up
  have q : (a.floor.toNat:Rat)=(a.floor:Rat) := by rw [←Rat.intCast_natCast,Int.toNat_of_nonneg (by omega)]
  have d : 1/x*x=1 := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  refine ⟨?_,?_,Rat.natCast_pos.mp co,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ pos;grind
  · apply Rat.le_of_mul_le_mul_right _ pos;grind
  · rw [Rat.natCast_add,Rat.natCast_mul,q,←num]
    calc
      _ = (a.floor:Rat)*(x*v)+(1/x*x)*v := by grind
      _ = _ := by rw [d,Rat.one_mul]

end OnlineRTSP.Polytope
