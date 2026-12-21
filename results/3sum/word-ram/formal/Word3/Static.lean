import Word3.LogCount
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-! Fixed finite maps can be compiled into the code independently of
the size. The construction pays for comparisons and all control transfers. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X Y A B T : Type} {C : Context X} {D : Context Y}
  {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]

theorem Tests.change (h : Tests C P) (e : ∀ x, P x ↔ Q x) : Tests C Q := by
  apply NatFast.change h
  intro x
  by_cases h : P x
  · simp [boolNat,h,(e x).mp h]
  · simp [boolNat,h,mt (e x).mpr h]

theorem Tests.not (h : Tests C P) : Tests C (fun x => ¬P x) := by
  apply NatFast.change (NatFast.ite h (NatFast.const C 0) (NatFast.const C 1))
  intro x;by_cases t : P x <;> simp [boolNat,t]

theorem Tests.and (h : Tests C P) (k : Tests C Q) : Tests C (fun x => P x ∧ Q x) := by
  apply NatFast.change (NatFast.ite h k (NatFast.const C 0))
  intro x;by_cases t : P x <;> simp [boolNat,t]

theorem Tests.truth (C : Context X) (P : Prop) [Decidable P] :
    Tests C (fun _ => P) := NatFast.const _ _

open scoped Classical in
theorem Tests.all [Fintype A] (p : X → A → Prop)
    (k : ∀ a, Tests C (fun x => p x a)) : Tests C (fun x => ∀ a, p x a) := by
  have h (us : List A) : Tests C (fun x => ∀ a ∈ us, p x a) := by
    induction us with
    | nil => exact (Tests.truth C True).change fun _ => by simp
    | cons a us ih => exact ((k a).and ih).change fun _ => by simp
  exact (h Finset.univ.toList).change fun _ => by simp

/-- Only the finite image of a *fixed* symbol type is used below.
No running instance is packaged in a constant. -/
def Static (C : Context X) (v : X → A) : Prop :=
  ∀ f : A → ℕ, NatFast C (fun x => f (v x))

variable {v : X → A} {w : X → B}

theorem Static.change {w : X → A} (h : Static C v) (e : ∀ x, v x = w x) : Static C w :=
  (funext e : v=w) ▸ h

theorem Static.pull {π : Y → X} (h : Static C v) (e : Embeds D C π) :
    Static D (fun y => v (π y)) :=
  fun f => e.nat (h f)

theorem Static.map (h : Static C v) (f : A → B) : Static C (fun x => f (v x)) :=
  fun g => h (g ∘ f)

theorem Static.const (C : Context X) (a : A) : Static C (fun _ => a) :=
  fun f => NatFast.const C (f a)

theorem Static.test (h : Static C v) (p : A → Prop) [DecidablePred p] :
    Tests C (fun x => p (v x)) :=
  h (fun a => boolNat (p a))

theorem Static.select [Fintype A] (h : Static C v)
    {F : A → X → ℕ} (k : ∀ a, NatFast C (F a)) :
    NatFast C (fun x => F (v x) x) := by
  classical
  have part (us : List A) :
      NatFast C (fun x => if v x ∈ us then F (v x) x else 0) := by
    induction us with
    | nil => simpa using NatFast.const C 0
    | cons a us ih =>
      apply (NatFast.ite (h.test (fun i => i=a)) (k a) ih).change
      intro x
      by_cases e : v x = a <;> simp [e]
  simpa using part Finset.univ.toList

theorem Static.pair [Fintype A] (h : Static C v) (k : Static C w) :
    Static C (fun x => (v x,w x)) :=
  fun f => h.select (F:=fun i x => f (i,w x)) fun i => k (fun y => f (i,y))

theorem Static.ite (p : Tests C P) {w : X → A} (h : Static C v) (k : Static C w) :
    Static C (fun x => if P x then v x else w x) :=
  fun f => (NatFast.ite p (h f) (k f)).change fun x => by by_cases e : P x <;> simp [e]

open scoped Classical in
theorem Static.of_test [Fintype A] [DecidableEq A] (k : ∀ a, Tests C (fun x => v x=a)) :
    Static C v := by
  intro f
  have part (us : List A) : NatFast C (fun x => if v x ∈ us then f (v x) else 0) := by
    induction us with
    | nil => simpa using NatFast.const C 0
    | cons a us ih =>
      apply (NatFast.ite (k a) (NatFast.const C (f a)) ih).change
      intro x
      by_cases e : v x = a <;> simp [e]
  simpa using part Finset.univ.toList

theorem Static.decode [Fintype A] (encode : A → ℕ) (one : Function.Injective encode)
    (h : NatFast C (fun x => encode (v x))) : Static C v := by
  classical
  apply Static.of_test
  intro a
  apply Tests.change (P:=fun x => encode (v x)=encode a) (h.eq (NatFast.const C _))
  exact fun _ => one.eq_iff

theorem Static.pi [Fintype A] [Fintype B] {F : X → A → B}
    (h : ∀ a, Static C (fun x => F x a)) : Static C F := by
  classical
  apply Static.of_test
  intro f
  exact (Tests.all (fun x i => F x i = f i)
    (fun i => (h i).test (fun y => y = f i))).change fun _ => funext_iff.symm

end Word3.Ram
