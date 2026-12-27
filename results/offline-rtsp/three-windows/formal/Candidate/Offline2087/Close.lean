import Std

/-! End of §2.4. All charges refer to one actual post-matching forest.
The scalar inequalities make no compactness or continuity assumptions. -/
namespace Offline2087.Tail

def a : Rat := 103/200
def z := 1-a

def Q (x : Rat) := a + max z x + z*z / max z x

theorem z_pos : 0 < z := by decide +kernel
theorem nonneg_sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem gap (u v : Rat) (low : z ≤ u) (inc : u ≤ v) :
    0 ≤ (v + z*z/v) - (u + z*z/u) ∧
    (v + z*z/v) - (u + z*z/u) ≤ v-u := by
  have p := z_pos
  have pu : 0 < u := by grind
  have pv : 0 < v := by grind
  have ueq := Rat.div_mul_cancel (a:=z*z) (Rat.ne_of_gt pu)
  have veq := Rat.div_mul_cancel (a:=z*z) (Rat.ne_of_gt pv)
  have e : ((v+z*z/v)-(u+z*z/u))*(u*v) = (v-u)*(u*v-z*z) := by
    have e₁ := congrArg (fun b => b*v) ueq
    have e₂ := congrArg (fun b => b*u) veq
    grind
  have ge : z*z ≤ u*v := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right low (Rat.le_of_lt p)
    have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans low inc) (Rat.le_of_lt pu)
    grind
  have h := Rat.mul_nonneg (show 0 ≤ v-u by grind) (show 0 ≤ u*v-z*z by grind)
  have k := Rat.mul_nonneg (show 0 ≤ v-u by grind) (nonneg_sq z)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos pu pv) <;> grind

theorem monotone_and_slope (x y : Rat) (h : x ≤ y) :
    Q x ≤ Q y ∧ Q y ≤ Q x + (y-x) := by
  have := gap (max z x) (max z y) (by grind) (by grind)
  unfold Q
  grind

theorem easy (x : Rat) : a+x ≤ Q x ∧ 2-a ≤ Q x := by
  have l := gap z (max z x) Rat.le_refl (by grind)
  have v := Rat.mul_div_cancel (a:=z) (Rat.ne_of_gt z_pos)
  have p : 0 < max z x := by have := z_pos;grind
  have nn : 0 ≤ z*z / max z x := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.zero_mul]
    exact nonneg_sq _
  have hza : z=1-a := rfl
  unfold Q
  grind

/-- Paying for a closed component at its competent previsit removes exactly
that component from the remainder against which we rotate. -/
theorem peel (H e : Rat) (pe : 0 ≤ e) (small : e < z) (big : z ≤ H) :
    (z-e)*(z-e)/(H-e) ≤ z*z/H := by
  have pos : 0 < H-e := by grind
  have pos' : 0 < H := by grind
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  apply Rat.le_of_mul_le_mul_right _ pos'
  rw [show z*z/H*(H-e)*H = z*z/H*H*(H-e) by grind,Rat.div_mul_cancel (Rat.ne_of_gt pos')]
  have he : 0 ≤ (2*z-e)*H-z*z := by
    have := Rat.mul_nonneg (show 0 ≤ z-e by grind) (Rat.le_of_lt pos')
    have h := Rat.mul_le_mul_of_nonneg_left big (Rat.le_of_lt z_pos)
    grind
  have := Rat.mul_nonneg pe he
  grind

inductive Branch (H e V : Rat) : Prop
  | last (large : 1 ≤ a+e) (bound : V ≤ a+H)
  | short (small : a+e < 1) (len : H-e < 1-(a+e)) (bound : V ≤ 1+(H-e))
  | rotate (small : a+e < 1) (len : 1-(a+e) ≤ H-e)
      (bound : V ≤ a+e+(H-e)+(1-(a+e))*(1-(a+e))/(H-e))

theorem actual_branch (H e V : Rat) (nn : 0 ≤ e) (b : Branch H e V) :
    V ≤ Q H := by
  have hz : z = 1-a := rfl
  obtain ⟨one,two⟩ := easy H
  cases b with
  | last _ b => exact Rat.le_trans b one
  | short _ _ _ => grind
  | rotate s l b =>
    have big : z ≤ H := by grind
    have h := peel H e nn (by grind) big
    rw [show 1-(a+e)=z-e by grind] at b
    unfold Q
    rw [show max z H = H by grind]
    grind

theorem rotation_bill (s h F x u : Rat) (hp : 0 < h)
    (pre : x ≤ max (s-u) 0)
    (main : u ≤ 1) (long : 1-s ≤ h)
    (paid : 2*h*F ≤ (1-s)*(1-s)) :
    u+x+(h-max (u-s) 0)+2*F ≤ s+h+(1-s)*(1-s)/h ∧
    0 ≤ h-max (u-s) 0 := by
  have k : 2*F ≤ (1-s)*(1-s)/h := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    grind
  grind

theorem single (h F V : Rat) (small : h ≤ 36/25)
    (run : (h ≤ 1 ∧ V ≤ 1+h) ∨
      (1 < h ∧ 2*h*F ≤ (1-(1-h/2))*(1-(1-h/2)) ∧ V ≤ 1-h/2+h+2*F)) :
    V ≤ 52/25 := by
  rcases run with ⟨_,_⟩ | ⟨p,_,_⟩
  · grind
  · have : 2*F ≤ h/4 := by
      apply Rat.le_of_mul_le_mul_right _ (show 0 < h by grind)
      grind
    grind

end Offline2087.Tail
