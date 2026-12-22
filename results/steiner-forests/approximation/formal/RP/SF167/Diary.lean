import RP.SF167.Fan
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {S : Finset X} {x y z w : X}
    {i j k l : Bool} {s t q r : ℚ}


abbrev Paired (X : Type) := X → Bool → X → Bool → Prop
/-- A recorded pair, the resulting status after each event, and the optional
one-sided obligation. The latter has a time of concurrent double exposure. -/
structure Diary (X : Type) where
  age : X → ℚ
  nonneg : ∀ x,0 ≤ age x
  tie : X → ℚ
  hit : ℚ → Paired X
  seen : ℚ → Paired X
  mark : ℚ → X → X → Prop
  apart : ∀ ⦃t x i y j⦄, hit t x i y j → x≠y
  flip : ∀ ⦃t x i y j⦄, hit t x i y j → hit t y j x i
  openAt : ∀ ⦃t x i y j⦄, hit t x i y j → 0<t ∧ t ≤ age x
  retain : ∀ ⦃t x i y j⦄, hit t x i y j → seen t x i y j
  hold : ∀ ⦃t u x i y j⦄, t ≤ u → seen t x i y j → seen u x i y j
  join : ∀ ⦃t x i y j z k l⦄,age x ≤ t →
    seen t y j x i → seen t x k z l → seen t y j z l
  coincide : ∀ ⦃s t x i y j z k⦄,s ≤ t → t ≤ age y →
    hit s x i y j → hit t x i z k → y=z
  compete : ∀ ⦃s t x i y j z k⦄,s < t → t ≤ age y →
    seen s x i y j → hit t x i z k → x≠y → y=z
  due : ∀ ⦃t x y⦄,mark t x y → t ≤ age x ∧
    (age x < age y ∨ age x = age y ∧ tie x < tie y)
  unique : ∀ ⦃s t x y z⦄,mark s x y → mark t x z → y=z
  prior : ∀ ⦃s t x i y j z⦄,s ≤ t → t ≤ age y → hit s x i y j → mark t x z → y=z
  track : ∀ ⦃s t x i y j z⦄,s < t → t ≤ age y → seen s x i y j → x≠y → mark t x z → y=z
  after : ∀ ⦃s t x i y j z⦄,s ≤ t → mark s x z → hit t x i y j → y=z

namespace Diary
variable {a : Diary X} {M : Paired X}

def Meets (M : Paired X) (x y : X) := ∃ i j,M x i y j
def Lead (a : Diary X) (x y : X) := ∃ t,a.mark t x y
def ties (a : Diary X) (x y : X) := a.age x < a.age y ∨ a.age x=a.age y ∧ a.tie x<a.tie y

omit [DecidableEq X] in
theorem later (h : a.Lead x y) : a.ties x y := by
  obtain ⟨_,hh⟩ := h
  exact (a.due hh).2
omit [DecidableEq X] in
theorem unique_lead (h : a.Lead x y) (h' : a.Lead x z) : y=z := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,h'⟩ := h'
  exact a.unique h h'

structure Valid (a : Diary X) (S : Finset X) (s : ℚ) (M : Paired X) : Prop where
  apart : ∀ ⦃x i y j⦄,x ∈ S → y ∈ S → M x i y j → x≠y
  swap : ∀ ⦃x i y j⦄,x ∈ S → y ∈ S → M x i y j → M y j x i
  only : ∀ ⦃x i y j z k⦄,x ∈ S → y ∈ S → z ∈ S → M x i y j → M x i z k → y=z
  witnessed : ∀ ⦃x i y j⦄,x ∈ S → y ∈ S → M x i y j → a.seen s x i y j
  reserve : ∀ ⦃x i y j t z⦄,x ∈ S → y ∈ S → M x i y j → t ≤ s → a.mark t x z → y=z

def all (a : Diary X) (s : ℚ) (M : Paired X) (x y : X) :=
  Meets M x y ∨ (∃ t, s<t ∧ Meets (a.hit t) x y) ∨ a.Lead x y ∨ a.Lead y x

def record (a : Diary X) (M : Paired X) (s t : ℚ) : Paired X := fun x i y j =>
  M x i y j ∨ ∃ u,s < u ∧ u ≤ t ∧ a.hit u x i y j
def upon (S : Finset X) (M : Paired X) (x : X) :=
  (S.erase x).filter (Meets M x)
def remove (M : Paired X) (x : X) : Paired X := fun y j z k =>
  M y j z k ∨ y≠z ∧ ∃ i l,M y j x i ∧ M x l z k
end Diary
end
end R67.Clusters
