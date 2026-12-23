module

public import OFT.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-! A finite input law; policy randomization is separate. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset Function
structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  nn : ∀ a, 0 ≤ w a
  one : ∑ a, w a = 1

namespace Law
variable {α : Type} [Fintype α] (P : Law α)

def E (f : α → ℝ) : ℝ := ∑ a, P.w a * f a

theorem mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : P.E f ≤ P.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nn i)

theorem nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ P.E f :=
  sum_nonneg fun i _ => mul_nonneg (P.nn i) (h i)

theorem congr {f g : α → ℝ} (h : ∀ a, f a = g a) : P.E f = P.E g :=
  congrArg P.E (funext h)

@[simp] theorem const (z : ℝ) : P.E (fun _ => z) = z := by
  simp only [E,← Finset.sum_mul,P.one,one_mul]

theorem add (f g : α → ℝ) :
    P.E (fun a => f a + g a) = P.E f + P.E g := by
  simp only [E,mul_add,sum_add_distrib]

theorem sub (f g : α → ℝ) :
    P.E (fun a => f a - g a) = P.E f - P.E g := by
  simp only [E,mul_sub,sum_sub_distrib]

theorem scale (z : ℝ) (f : α → ℝ) :
    P.E (fun a => z * f a) = z * P.E f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem right (f : α → ℝ) (z : ℝ) :
    P.E (fun a => f a * z) = P.E f * z := by simp [E,← mul_assoc,sum_mul]

theorem div (f : α → ℝ) (z : ℝ) :
    P.E (fun a => f a / z) = P.E f / z := by simp only [div_eq_mul_inv,P.right]

theorem sumE {ι : Type} (s : Finset ι) (f : α → ι → ℝ) :
    P.E (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, P.E (fun a => f a i) := by
  unfold E
  simp only [mul_sum]
  rw [sum_comm]

def unit : Law Unit := ⟨fun _ => 1,by simp,by simp⟩

@[simp] theorem unit_E (f : Unit → ℝ) : unit.E f = f () := by simp [E,unit]

def mix (q : ℝ) (h : 0 ≤ q) (h' : q ≤ 1) : Law (Option α) where
  w i := Option.elim i (1-q) (fun v => q*P.w v)
  nn := by
    rintro (_|a)
    · exact sub_nonneg.mpr h'
    · exact mul_nonneg h (P.nn a)
  one := by
    rw [Fintype.sum_option]
    simp [Option.elim,← mul_sum, P.one]

theorem mix_E (q : ℝ) (h : 0 ≤ q) (h' : q ≤ 1) (f : Option α → ℝ) :
    (P.mix q h h').E f = (1-q)*f none + q*P.E (fun a => f (some a)) := by
  unfold E
  rw [Fintype.sum_option,mul_sum]
  simp [mix,Option.elim,mul_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def iid (I : Type) [Fintype I] [DecidableEq I] : Law (I → α) where
  w ω := ∏ i, P.w (ω i)
  nn _ := prod_nonneg (fun _ _ => P.nn _)
  one := by
    have h := Fintype.prod_sum (κ:=fun _ : I => α) (fun _ a => P.w a)
    simpa [P.one] using h.symm

def swapOne (i : ι) : ((ι → α) × α) ≃ ((ι → α) × α) where
  toFun a := (update a.1 i a.2, a.1 i)
  invFun a := (update a.1 i a.2, a.1 i)
  left_inv := by rintro ⟨x,a⟩; simp
  right_inv := by rintro ⟨x,a⟩; simp

theorem resample (i : ι) (f : (ι → α) → ℝ) :
    (P.iid ι).E f = (P.iid ι).E fun ω => P.E fun a => f (update ω i a) := by
  let D := P.iid ι
  let g : ((ι → α) × α) → ℝ := fun p => D.w p.1 * (P.w p.2 * f p.1)
  have h := (swapOne (α:=α) i).sum_comp g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  calc
    _ = ∑ ω, ∑ a, g (ω,a) := by
      apply sum_congr rfl
      intro ω _
      dsimp [g,D]
      rw [← mul_sum,← Finset.sum_mul,P.one,one_mul]
    _ = _ := h.symm
    _ = _ := by
      apply sum_congr rfl
      intro ω _
      dsimp only
      rw [E,mul_sum]
      refine sum_congr rfl ?_
      intro a _
      change D.w (update ω i a) * (P.w (ω i) * f (update ω i a)) =
        D.w ω * (P.w a * f (update ω i a))
      have w (v : ι → α) : D.w v = P.w (v i) * ∏ j ∈ univ.erase i, P.w (v j) :=
        (mul_prod_erase _ (fun j => P.w (v j)) (mem_univ i)).symm
      rw [w,w,update_self]
      have he : ∏ j ∈ univ.erase i, P.w (update ω i a j) = ∏ j ∈ univ.erase i, P.w (ω j) :=
        prod_congr rfl fun j hj => by simp [Function.update_of_ne (mem_erase.mp hj).1]
      rw [he]
      ring

theorem marginal (i : ι) (f : α → ℝ) :
    (P.iid ι).E (fun ω => f (ω i)) = P.E f := by
  rw [P.resample i]
  simp

theorem prod_cross (i j : ι) (hne : i ≠ j) (f g : α → ℝ) :
    (P.iid ι).E (fun ω => f (ω i) * g (ω j)) = P.E f * P.E g := by
  rw [P.resample i]
  simp only [update_self,update_of_ne (Ne.symm hne), P.right]
  rw [scale,P.marginal]

theorem centered_sq (f : α → ℝ) :
    P.E (fun a => (f a - P.E f)^2) = P.E (fun a => (f a)^2) - (P.E f)^2 := by
  have he := P.congr (f:=fun a => (f a - P.E f)^2)
    (g:=fun a => (f a)^2 - (2 * P.E f) * (f a) + (P.E f)^2) (fun a => by ring)
  rw [he,add,sub,scale,const]; ring

theorem variance (f : ι → α → ℝ) :
    (P.iid ι).E (fun ω => ((∑ i, f i (ω i)) - ∑ i, P.E (f i))^2) =
    ∑ i, P.E (fun a => (f i a - P.E (f i))^2) := by
  let g : ι → α → ℝ := fun i a => f i a - P.E (f i)
  have hzero (i : ι) : P.E (g i) = 0 := by simp [g,sub]
  have hsq (ω : ι → α) : ((∑ i, f i (ω i)) - ∑ i, P.E (f i))^2 =
      ∑ i, ∑ j, g i (ω i) * g j (ω j) := by
    rw [← sum_sub_distrib,sq,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
  simp only [hsq,sumE]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · have hh := P.marginal i (fun a => g i a ^ 2)
    simp only [sq] at hh ⊢
    exact hh
  · intro j _ hj
    rw [P.prod_cross i j (Ne.symm hj),hzero,zero_mul]
  · simp
end Law
end OFT
