import Candidate.PositiveBlock
import Candidate.BlockProducts
namespace OnlineRTSP.Bernstein

variable {x y u v p q a b c : Rat} {m n i j k : Nat} {r s t : Term}
variable {l z : List Term} {f g : Pack} {e : Int}


structure Four where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Four.store (z : Four) : Pack :=
  ⟨z.a+z.b*place+z.c*place^5+z.d*place^6,
    (z.a.natAbs:Int)+(z.b.natAbs:Int)+(z.c.natAbs:Int)+(z.d.natAbs:Int)⟩

def interpolate (x a b : Rat) := (1-x)*a+x*b
def Four.eval (r : Four) (x y : Rat) :=
  interpolate y (interpolate x (r.a:Rat) (r.b:Rat)) (interpolate x (r.c:Rat) (r.d:Rat))
def unit := (Four.mk 1 1 1 1).store

theorem constant_at (x a : Rat) : interpolate x a a=a := by unfold interpolate;grind

theorem shape (x y : Rat) (z : Four) :
    Expansion x y 1 z.store (z.eval x y) := by
  refine ⟨[⟨0,0,z.a⟩,⟨1,0,z.b⟩,⟨0,1,z.c⟩,⟨1,1,z.d⟩],?_,?_,?_,?_⟩
  · simp [InRange,Term.valid]
  · change z.a*place^0+(z.b*place^1+(z.c*place^5+(z.d*place^6+0)))=_
    rw [Int.pow_zero,Int.mul_one,Int.pow_one]
    dsimp only [Four.store];omega
  · dsimp only [whole,List.foldr_cons,List.foldr_nil,size,Four.store];omega
  · simp only [sumOn,List.foldr_cons,List.foldr_nil,amount,weight,Nat.sub_zero,Nat.sub_self,
      Rat.pow_zero,Rat.pow_one,Four.eval,interpolate];grind

theorem unit_ok (x y : Rat) : Expansion x y 1 unit 1 := by
  apply (shape x y ⟨1,1,1,1⟩).change
  simp only [Four.eval,constant_at,Rat.intCast_one]

theorem interpolate_hull (xl : 0≤x) (xu : x≤1) (h : a≤b) :
    a≤interpolate x a b ∧ interpolate x a b≤b := by
  have := Rat.mul_le_mul_of_nonneg_left h xl
  have := Rat.mul_le_mul_of_nonneg_left h (show 0≤1-x by grind)
  unfold interpolate;grind

theorem hit (lo : a≤v) (hi : v≤b) : ∃ x, 0≤x ∧ x≤1 ∧ v=interpolate x a b := by
  by_cases e : a=b
  · exact ⟨0,Rat.le_refl,by decide +kernel,by rw [e,constant_at];grind⟩
  · have k : 0<b-a := by grind
    have j := Rat.div_mul_cancel (a:=v-a) (Rat.ne_of_gt k)
    refine ⟨(v-a)/(b-a),?_,?_,?_⟩
    · apply Rat.le_of_mul_le_mul_right _ k;rw [Rat.zero_mul,j];grind
    · apply Rat.le_of_mul_le_mul_right _ k;rw [Rat.one_mul,j];grind
    · unfold interpolate;grind

theorem UnitBox.mix (h : UnitBox x y) (f : Four) (a : Rat)
    (w : a≤(f.a:Rat) ∧ a≤(f.b:Rat) ∧ a≤(f.c:Rat) ∧ a≤(f.d:Rat)) :
    a≤f.eval x y := by
  have fit (u v z : Rat) (l : a≤u) (r : a≤v) (v0 : 0≤z) (v1 : z≤1) :
      a≤interpolate z u v := by
    have := Rat.mul_le_mul_of_nonneg_left r v0
    have := Rat.mul_le_mul_of_nonneg_left l (show 0≤1-z by grind)
    unfold interpolate;grind
  exact fit _ _ y (fit _ _ x w.1 w.2.1 h.left h.right)
    (fit _ _ x w.2.2.1 w.2.2.2 h.left h.right) h.bottom h.top

end OnlineRTSP.Bernstein

