import RP.SF167.Constants
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
/-! A closed, finite rational system. Eliminate a coordinate at a
tight bound in a nonworsening direction, substituting the same
rational affine expression into all rows and into the objective. -/
namespace R67.RationalLP
open Finset
noncomputable section
open scoped Classical

variable {X I : Type} {A B : Finset X} {i : X}
    {f g : (X → ℝ) → ℝ} {v w : X → ℝ}


inductive Allowed (A : Finset X) : ((X → ℝ) → ℝ) → Prop
  | flat (c : ℚ) : Allowed A (fun _ => (c:ℝ))
  | coord (i : X) (hi : i ∈ A) : Allowed A (fun z => z i)
  | add {f g : (X → ℝ) → ℝ} (hf : Allowed A f) (hg : Allowed A g) :
      Allowed A (fun z => f z + g z)
  | mul (c : ℚ) {f : (X → ℝ) → ℝ} (hf : Allowed A f) : Allowed A (fun z => (c:ℝ) * f z)

namespace Allowed

theorem zero (A : Finset X) : Allowed A (fun _ => 0) := by simpa using flat (A:=A) 0

theorem neg (hf : Allowed A f) : Allowed A (fun x => -f x) := by
  simpa only [Rat.cast_neg,Rat.cast_one,neg_one_mul] using hf.mul (-1)

theorem sub (hf : Allowed A f) (hg : Allowed A g) : Allowed A (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem divided (hf : Allowed A f) (c : ℚ) : Allowed A (fun x => f x/c) := by
  simpa only [Rat.cast_inv,div_eq_mul_inv,mul_comm] using hf.mul c⁻¹

theorem more (hf : Allowed A f) (hs : A ⊆ B) : Allowed B f := by
  induction hf with
  | flat c => exact flat _
  | coord i hi => exact coord i (hs hi)
  | add _ _ ih hj => exact ih.add hj
  | mul c _ ih => exact ih.mul c

theorem depends (hf : Allowed A f) (h : ∀ x ∈ A, v x=w x) : f v=f w := by
  induction hf with
  | flat => rfl
  | coord i hi => exact h i hi
  | add _ _ ih hj => exact congrArg₂ (·+·) ih hj
  | mul c _ ih => exact congrArg ((c:ℝ)*·) ih

theorem rational (hf : Allowed A f) (r : X → ℚ) :
    ∃ q : ℚ, f (fun x => r x)=(q:ℝ) := by
  induction hf with
  | flat c => exact ⟨c,rfl⟩
  | coord i _ => exact ⟨r i,rfl⟩
  | add _ _ ih hj =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := hj
    exact ⟨a+b,by simp only [ha,hb,Rat.cast_add]⟩
  | mul c _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨c*a,by simp only [ha,Rat.cast_mul]⟩

variable [DecidableEq X]
theorem separate (hf : Allowed (insert i A) f) :
    ∃ c : ℚ, ∃ g, Allowed A g ∧ ∀ z, f z=(c:ℝ)*z i+g z := by
  induction hf with
  | flat c => exact ⟨0,_,flat c,fun _ => by simp⟩
  | coord j hj =>
    rcases mem_insert.mp hj with rfl|h
    · exact ⟨1,_,zero A,fun _ => by simp⟩
    · exact ⟨0,_,coord j h,fun _ => by simp⟩
  | add _ _ ih hj =>
    obtain ⟨a,F,hF,h1⟩ := ih
    obtain ⟨b,G,hG,h2⟩ := hj
    refine ⟨a+b,_,hF.add hG,fun z => ?_⟩
    simp only [h1,h2,Rat.cast_add]
    ring
  | mul c _ ih =>
    obtain ⟨a,F,hF,h1⟩ := ih
    refine ⟨c*a,_,hF.mul c,fun z => ?_⟩
    simp only [h1,Rat.cast_mul]
    ring

end Allowed
end
end R67.RationalLP
