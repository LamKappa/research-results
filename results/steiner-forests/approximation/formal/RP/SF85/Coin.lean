import RP.SF85.TwoLetters
namespace R85.Coins
noncomputable section
open Finset
open scoped Classical
variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A]

def avg (f : A → ℚ) := (∑ x,f x)/(Fintype.card A:ℚ)
omit [Nonempty A] in
theorem mean_mono {f g : A → ℚ} (he : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right
      (sum_le_sum fun x _ => he x) (Nat.cast_nonneg _)
theorem flat (x : ℚ) : avg (fun _ : A => x) = x := by
  have h : 0 < (Fintype.card A:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg,sum_const,nsmul_eq_mul,card_univ,mul_div_cancel_left₀ _ h.ne']
theorem lower {f : A → ℚ} {x : ℚ} (h : ∀ a,x ≤ f a) : x ≤ avg f :=
  (flat (A:=A) x).symm.le.trans (mean_mono h)
theorem upper {f : A → ℚ} {x : ℚ} (h : ∀ a,f a ≤ x) : avg f ≤ x :=
  (mean_mono h).trans_eq (flat (A:=A) x)
omit [Nonempty A] in
theorem add (f g : A → ℚ) :
    avg (fun x => f x+g x)=avg f+avg g := by simp only [avg,sum_add_distrib,add_div]
omit [Nonempty A] in
theorem right (y : ℚ) (f : A → ℚ) :
    avg (fun x => f x*y)=avg f*y := by simp only [avg,←sum_mul,div_mul_eq_mul_div]
omit [Nonempty A] in
theorem on_finset {I : Type} (S : Finset I) (f : A → I → ℚ) :
    (∑ i ∈ S,avg fun a => f a i)=avg (fun a => ∑ i ∈ S,f a i) := by
  simp only [avg,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]

def toss (x : X) : (X → Bool) ≃ (X → Bool) where
  toFun := fun f y => if y=x then !(f x) else f y
  invFun := fun f y => if y=x then !(f x) else f y
  left_inv := by
    intro f
    funext y
    by_cases h : y=x <;> simp [h]
  right_inv := by
    intro f
    funext y
    by_cases h : y=x <;> simp [h]

omit [Nonempty A] in
theorem same (p : A ≃ A) (w : A → ℚ) : avg (fun x => w (p x))=avg w := by
  rw [avg,avg,p.sum_comp]

omit [Fintype X] in
theorem original (x : X) (f : X → Bool) : toss x f x = !(f x) := by simp [toss]
omit [Fintype X] in
theorem other {x y : X} (h : x≠y) (f : X → Bool) : toss y f x=f x := by simp [toss,h]

theorem independent (w : (X → Bool) → ℚ) {x y : X} (h : x≠y)
    {u v : ℚ} (hu : 0≤u) (hv : 0≤v)
    (p q : Bool → ℚ) (hp : ∀ i,2*u ≤ p i+p (!i)) (hq : ∀ i,2*v ≤ q i+q (!i))
    (hw : ∀ f,p (f x)*q (f y) ≤ w f) : u*v ≤ avg w := by
  let z : (X → Bool) → ℚ := fun f => p (f x)*q (f y)
  have ha := mean_mono hw
  have he : 4*(u*v) ≤ avg (fun f => z f+z (toss x f)+z (toss y f)+z (toss x (toss y f))) := by
    apply lower
    intro f
    have h₁ := hp (f x)
    have h₂ := hq (f y)
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁)
    simp only [z,original,other h,other (Ne.symm h)]
    linarith only [h₃]
  have ht := same ((toss y).trans (toss x)) z
  simp only [Equiv.trans_apply] at ht
  rw [add,add,add,same (toss x),same (toss y),ht] at he
  exact le_trans (show u*v≤avg z by linarith only [he]) ha

end
end R85.Coins
