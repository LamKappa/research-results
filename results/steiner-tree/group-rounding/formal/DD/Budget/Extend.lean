import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import DD.Constants
/-! A positive linear price calculus for bounded reservations. The original
smooth integrals are preserved exactly. Monotonicity is asserted only for
increments bounded by an integrable majorant. There is no assumption that
a clipped amount has a smooth antiderivative. -/
namespace DD.Budget
noncomputable section

variable {ι : Type} {D : ι → Prop} {H : (ι → ℝ) → ℝ → Prop}

structure Rules (D : ι → Prop) (H : (ι → ℝ) → ℝ → Prop) : Prop where
  zero : H 0 0
  add : ∀ {f g a b}, H f a → H g b → H (f+g) (a+b)
  scale : ∀ r : ℝ, ∀ {f a}, H f a → H (r • f) (r*a)
  le : ∀ {f g a b}, H f a → H g b → (∀ i, D i → f i ≤ g i) → a ≤ b

structure Eval (D : ι → Prop) (H : (ι → ℝ) → ℝ → Prop) where
  pay : (ι → ℝ) →ₗ[ℝ] ℝ
  agrees : ∀ {f a}, H f a → pay f = a
  positive : ∀ {f g : ι → ℝ} {z}, H g z → (∀ i, D i → 0 ≤ f i ∧ f i ≤ g i) → 0 ≤ pay f

def Major (D : ι → Prop) (H : (ι → ℝ) → ℝ → Prop) (f : ι → ℝ) :=
  ∃ g z, H g z ∧ ∀ i, D i → f i ≤ g i

namespace Rules
variable (m : Rules D H)
include m

theorem unique {f a b} (h : H f a) (k : H f b) : a = b :=
  le_antisymm (m.le h k fun _ _ => le_rfl) (m.le k h fun _ _ => le_rfl)

theorem major_zero : Major D H 0 := ⟨_,_,m.zero,fun _ _ => le_rfl⟩

theorem major_add {f g} (a : Major D H f) (b : Major D H g) :
    Major D H (f+g) := by
  obtain ⟨u,w,s,t⟩ := a
  obtain ⟨v,z,h,l⟩ := b
  exact ⟨_,_,m.add s h,fun i hi => add_le_add (t i hi) (l i hi)⟩

theorem major_scale {r : ℝ} (hr : 0 ≤ r) {f} (a : Major D H f) :
    Major D H (r • f) := by
  obtain ⟨u,w,s,t⟩ := a
  exact ⟨_,_,m.scale r s,fun i hi => mul_le_mul_of_nonneg_left (t i hi) hr⟩

theorem major_neg {f v} (a : H f v) : Major D H (-f) := by
  refine ⟨_,_,m.scale (-1) a,?_⟩
  intro i hi; simp

def bounded : Submodule ℝ (ι → ℝ) where
  carrier := { f | Major D H f ∧ Major D H (-f) }
  zero_mem' := ⟨m.major_zero,by rw [neg_zero];exact m.major_zero⟩
  add_mem' := fun h k =>
    ⟨m.major_add h.1 k.1,by rw [neg_add];exact m.major_add h.2 k.2⟩
  smul_mem' := by
    intro r f hf
    change Major D H _ ∧ Major D H _
    rcases le_total 0 r with hr|hr
    · exact ⟨m.major_scale hr hf.1,by rw [← smul_neg];exact m.major_scale hr hf.2⟩
    · have s := neg_nonneg.mpr hr
      exact ⟨by simpa using m.major_scale s hf.2,by simpa using m.major_scale s hf.1⟩

theorem belongs {f v} (a : H f v) : f ∈ m.bounded :=
  ⟨⟨_,_,a,fun _ _ => le_rfl⟩,m.major_neg a⟩

def smooth : Submodule ℝ m.bounded where
  carrier := { y | ∃ z, H (y:ι → ℝ) z }
  zero_mem' := ⟨0,m.zero⟩
  add_mem' := by
    rintro y z ⟨u,h⟩ ⟨v,k⟩
    exact ⟨_,m.add h k⟩
  smul_mem' := by
    rintro q y ⟨u,h⟩
    exact ⟨_,m.scale q h⟩

def read (y : m.smooth) := Classical.choose
  (show ∃ z, H (y.val:ι → ℝ) z from y.property)

theorem spec (y : m.smooth) : H (y.val:ι → ℝ) (m.read y) :=
  Classical.choose_spec (show ∃ z, H (y.val:ι → ℝ) z from y.property)

def price : m.bounded →ₗ.[ℝ] ℝ :=
  ⟨m.smooth,⟨⟨m.read,fun a b => m.unique (m.spec (a+b)) (m.add (m.spec a) (m.spec b))⟩,
    fun r y => m.unique (m.spec (r • y)) (m.scale r (m.spec y))⟩⟩

def nonneg : PointedCone ℝ m.bounded where
  carrier := { y | ∀ i, D i → 0 ≤ (y:ι → ℝ) i }
  zero_mem' := fun _ _ => le_rfl
  add_mem' := fun h k i hi => add_nonneg (h i hi) (k i hi)
  smul_mem' := fun ⟨_,hr⟩ _ h i hi => mul_nonneg hr (h i hi)

theorem positive (y : m.price.domain) (h : (y:m.bounded) ∈ m.nonneg) :
    0 ≤ m.price y :=
  m.le m.zero (m.spec y) (fun i hi => h i hi)

theorem dense (y : m.bounded) : ∃ x : m.price.domain, (x:m.bounded) + y ∈ m.nonneg := by
  obtain ⟨u,v,t,h⟩ := y.property.2
  refine ⟨⟨⟨u,m.belongs t⟩,v,t⟩,?_⟩
  intro i hi
  change 0 ≤ u i+(y:ι → ℝ) i
  exact neg_le_iff_add_nonneg.mp (h i hi)

theorem extension : Nonempty (Eval D H) := by
  obtain ⟨g,hg,pg⟩ := riesz_extension m.nonneg m.price m.positive m.dense
  obtain ⟨G,key⟩ := g.exists_extend
  have ext (y : m.bounded) : G (y:ι → ℝ) = g y := DFunLike.congr_fun key y
  refine ⟨G,?_,?_⟩
  · intro f a ha
    let y : m.smooth := ⟨⟨f,m.belongs ha⟩,a,ha⟩
    exact (ext y.val).trans ((hg y).trans (m.unique (m.spec y) ha))
  · intro f u a ha h
    have h1 : Major D H f := ⟨_,_,ha,fun i hi => (h i hi).2⟩
    have h2 : Major D H (-f) := ⟨_,_,m.zero,fun i hi => neg_nonpos.mpr (h i hi).1⟩
    let y : m.bounded := ⟨f,h1,h2⟩
    exact (pg y fun i hi => (h i hi).1).trans_eq (ext y).symm
end Rules
end
end DD.Budget
