import Candidate.BitInquire
namespace OnlineRTSP.Bit
open Stack Polytope

theorem ceil_eq (a : Rat) : -(-a).floor=a.ceil := by
  have p : a.ceil ≤ -(-a).floor := by
    apply Rat.ceil_le_iff.mpr
    rw [Rat.intCast_neg];have := Rat.floor_le (-a);grind
  have d : -a.ceil ≤ (-a).floor := by
    apply Rat.le_floor_iff.mpr
    rw [Rat.intCast_neg];have := Rat.le_ceil (x:=a);grind
  omega

theorem int_size (i : Int) : OnlineRTSP.width (i:Rat) = digits i.natAbs := by
  rw [OnlineRTSP.width,Rat.num_intCast,Rat.den_intCast]
  have := digits_pos i.natAbs
  rw [show digits 1=1 by rfl];omega

theorem floor_size (x : Rat) : OnlineRTSP.width (x.floor:Rat) ≤ OnlineRTSP.width x := by
  rw [int_size,Rat.floor_def]
  exact Nat.le_trans (digits_mono (Int.natAbs_ediv_le_natAbs ..)) (Nat.le_max_left ..)

theorem ceil_size (x : Rat) : OnlineRTSP.width (x.ceil:Rat) ≤ OnlineRTSP.width x := by
  rw [←ceil_eq,Rat.intCast_neg,width_neg]
  exact Nat.le_trans (floor_size _) (by rw [width_neg];omega)

theorem rat_integer (x : Int) : Rat.divInt x 1=(x:Rat) := by
  have e := Rat.num_divInt_den (x:Rat)
  rw [Rat.num_intCast,Rat.den_intCast] at e;exact e

theorem inv_fraction (a : Rat) :
    1/(a-(a.floor:Rat)) = Rat.divInt (a.den:Int) (a.num % (a.den:Int)) := by
  have e := Rat.divInt_sub_divInt a.num a.floor (d₁:=(a.den:Int)) (d₂:=1)
    (by have := a.den_nz;omega) (by decide)
  rw [Rat.num_divInt_den,rat_integer,Int.mul_one,Int.mul_one,Int.mul_comm a.floor,
    Rat.floor_def,←Int.emod_def] at e
  rw [Rat.div_def,Rat.one_mul,Rat.floor_def,e,Rat.inv_divInt]

theorem inv_size (a : Rat) : OnlineRTSP.width (1/(a-a.floor)) ≤ OnlineRTSP.width a := by
  rw [inv_fraction]
  have h := a.den_pos
  have z := Int.emod_nonneg a.num (b:=(a.den:Int)) (by omega)
  have y := Int.emod_lt_of_pos a.num (b:=(a.den:Int)) (by omega)
  apply Nat.le_trans (width_quot ..)
  have t := digits_mono (show (a.num%(a.den:Int)).natAbs ≤ a.den by omega)
  change max (digits a.den) _ ≤ max (digits a.num.natAbs) (digits a.den)
  omega

abbrev Window := Rat × Rat
def nextWindow (p : Window) : Window :=
  if (p.1.ceil:Rat) ≤ p.2 then p else
    (1/(p.2-p.1.floor),1/(p.1-p.1.floor))

structure WindowValid (m : Nat) (p : Window) : Prop where
  pos : 1 ≤ p.1
  order : p.1 ≤ p.2
  left : OnlineRTSP.width p.1 ≤ m
  right : OnlineRTSP.width p.2 ≤ m

theorem WindowValid.step {m p} (h : WindowValid m p) : WindowValid m (nextWindow p) := by
  rcases p with ⟨a,b⟩
  obtain ⟨u,v,left,right⟩ := h
  simp only [nextWindow] at *
  split
  · exact ⟨u,v,left,right⟩
  · rename_i e
    have ⟨_,lo,hi⟩ := near_integer u e v
    have eq : b.floor=a.floor := by
      have p' : a.floor ≤ b.floor := Rat.le_floor_iff.mpr (by grind)
      have b' := Rat.floor_le b
      have q' : b.floor < a.floor+1 := Rat.intCast_lt_intCast.mp
        (by rw [Rat.intCast_add,Rat.intCast_one];grind)
      omega
    have z : 0 < b-a.floor := by grind
    refine ⟨?_,inverse_decreases (by grind : 0<a-a.floor) (by grind),?_,Nat.le_trans (inv_size a) left⟩
    · apply Rat.le_of_mul_le_mul_right _ z
      rw [Rat.div_mul_cancel (Rat.ne_of_gt z)];grind
    · simp only;rw [←eq]
      exact Nat.le_trans (inv_size b) right

theorem WindowValid.iter {m p} (h : WindowValid m p) (k : Nat) :
    WindowValid m (repeatN nextWindow p k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.step

theorem WindowValid.bound {m p} (h : WindowValid m p) : width p ≤ 16*m+15 := by
  change width (p.1,p.2) ≤ _
  rw [width_pair];have := h.left;have := h.right
  have := (rwidth p.1).2;have := (rwidth p.2).2;omega

theorem WindowValid.simplest {m p} (h : WindowValid m p) (k : Nat) :
    OnlineRTSP.width (Polytope.simplest k p.1 p.2) ≤ m+k*(m+2) := by
  induction k generalizing p with
  | zero => rw [Polytope.simplest,Nat.zero_mul,Nat.add_zero];exact h.left
  | succ k ih =>
    rw [Polytope.simplest,Nat.succ_mul]
    split
    · exact Nat.le_trans (ceil_size _) (Nat.le_trans h.left (Nat.le_add_right ..))
    · rename_i z
      have prev := ih h.step
      simp only [nextWindow,ite_eq_right z] at prev
      let b := Polytope.simplest k (1/(p.2-p.1.floor)) (1/(p.1-p.1.floor))
      have q : OnlineRTSP.width b ≤ m+k*(m+2) := prev
      have e := width_div 1 b
      rw [width_one] at e
      have := width_add (p.1.floor:Rat) (1/b)
      have := Nat.le_trans (floor_size _) h.left
      change OnlineRTSP.width ((p.1.floor:Rat)+1/b) ≤ _
      omega
end OnlineRTSP.Bit
