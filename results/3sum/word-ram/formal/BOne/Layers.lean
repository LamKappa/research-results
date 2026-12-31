import BOne.Buckets

/-! Assemble the position layers by a disjoint sum. Empty source
positions contribute zero even when their chosen colour coincides with
another label. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Buckets
open Finset Word3.Rank

variable {Z C : Type} [DecidableEq Z] [AddCommMonoid C] {K : ℕ}
  {L R T : Buckets Z C}

theorem weighted (h : L.bounded K) (z : Z) (f : ℤ → ℤ) (g : C → ℤ) :
    (∑ i ∈ range K, g (L.paint i z) * L.fetch f i z) =
    ∑ x ∈ L.keys, if L.site x = z then g (L.label x)*f x else 0 := by
  rw [← L.each h z (fun x => g (L.label x)*f x)]
  refine sum_congr rfl fun i _ => ?_
  rw [fetch,fetch,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  by_cases he : L.atSite i z a
  · rw [ite_eq_left he,ite_eq_left he,paint,L.fetch_at L.label ha he]
  · simp [he]

theorem pair (hL : L.bounded K) (hR : R.bounded K)
    (x y : Z) (f g : ℤ → ℤ) (w : C → C → ℤ) :
    (∑ i ∈ range K, ∑ j ∈ range K,
       w (L.paint i x) (R.paint j y) * (L.fetch f i x * R.fetch g j y)) =
    ∑ a ∈ L.keys, ∑ b ∈ R.keys,
       if L.site a = x ∧ R.site b = y then w (L.label a) (R.label b)*(f a*g b) else 0 := by
  have row (i : ℕ) :
      (∑ j ∈ range K, w (L.paint i x) (R.paint j y) * (L.fetch f i x * R.fetch g j y)) =
      ∑ b ∈ R.keys, if R.site b = y then w (L.paint i x) (R.label b)*(L.fetch f i x*g b) else 0 := by
    have he := weighted hR y g (fun c => w (L.paint i x) c * L.fetch f i x)
    simpa only [mul_assoc] using he
  simp_rw [row]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  by_cases h : R.site b = y
  · have he := weighted hL x f (fun c => w c (R.label b) * g b)
    simpa only [h,ite_true,and_true,mul_assoc,mul_comm (g b)] using he
  · simp [h]

variable {H E U A : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup A] [DecidableEq H] [DecidableEq E]

abbrev Input (H E U A : Type) := Buckets (Site H E) (U × A)
def layer (L R T : Input H E U A) (f g : ℤ → ℤ) (i j k : ℕ) : Cells H E U A where
  F := L.paint i
  G := R.paint j
  D := T.paint k
  A := L.fetch f i
  B := R.fetch g j

def okay (L R T : Input H E U A) (z : ℤ) (y : H) (a b : ℤ) : Prop :=
  L.site a + R.site b = T.site z ∧ (R.site b).1 = y ∧ L.label a + R.label b = T.label z

variable [Fintype E]

def recombine (L R T : Input H E U A) (K : ℕ) (f g : ℤ → ℤ) (z : ℤ) (y : H) :=
  ∑ i ∈ range K, ∑ j ∈ range K,
    (layer L R T f g i j (T.index z)).raw (T.site z) y

variable {X Y Q : Input H E U A}
theorem cooked (hX : X.bounded K) (hY : Y.bounded K)
    (f g : ℤ → ℤ) (z : ℤ) (hz : z ∈ Q.keys) (y : H) :
    recombine X Y Q K f g z y =
      ∑ a ∈ X.keys, ∑ b ∈ Y.keys, if okay X Y Q z y a b then f a*g b else 0 := by
  let w := fun c d : U × A => if c+d = Q.label z then (1:ℤ) else 0
  have e : Q.paint (Q.index z) (Q.site z) = Q.label z :=
    Q.fetch_at Q.label hz ⟨rfl,rfl⟩
  have h (t : E) := pair hX hY (Q.site z-(y,t)) (y,t) f g w
  have eq : recombine X Y Q K f g z y =
      ∑ t : E, ∑ a ∈ X.keys, ∑ b ∈ Y.keys,
        if X.site a = Q.site z-(y,t) ∧ Y.site b = (y,t)
        then w (X.label a) (Y.label b)*(f a*g b) else 0 := by
    simp_rw [←h]
    rw [sum_comm (s:=univ (α:=E))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=univ (α:=E))]
    refine sum_congr rfl fun j _ => ?_
    simp only [layer,Cells.raw,e,w,ite_mul,one_mul,zero_mul]
  rw [eq,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single (Y.site b).2]
  · have h₀ : Y.site b = (y,(Y.site b).2) ↔ (Y.site b).1 = y := by simp [Prod.ext_iff]
    by_cases hy : (Y.site b).1 = y
    · subst y
      simp [w,okay,eq_sub_iff_add_eq,ite_and]
    · simp [h₀,hy,okay]
  · intro t ht
    exact ite_eq_right fun hh => ht (congrArg Prod.snd hh.2).symm

end BOne.Buckets
