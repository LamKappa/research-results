import BOne.SplitKeys
import Mathlib.Data.Fintype.Sigma

/-! Each right key is paired with the left keys of the same displacement
and layout. The equality of the recombined word with the selected receiver
can be tested *after* enumerating nonzero-difference matches. -/
noncomputable section
set_option autoImplicit false
namespace BOne
open Shell BOne.Flag Finset
open scoped Classical

structure Windows {H E U W O G : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
    [AddCommGroup G] (R : Encoding (Pt H E U) W O G) (d : G) where
  I : Type
  M : I → Type
  Z : I → Type
  [fi : Fintype I]
  [fm : ∀ i, Fintype (M i)]
  [fz : ∀ i, Fintype (Z i)]
  data : ∀ i, SplitKeys H E U (M i) (Z i)
  join : (Σ i, M i × Z i) ≃ W
  before : ∀ i m z, R.get (join ⟨i,m,z⟩) = (data i).old m z
  after : ∀ i m z, R.get (R.move d (join ⟨i,m,z⟩)) = (data i).new m z

attribute [instance] Windows.fi Windows.fm Windows.fz

namespace Windows
variable {H E U C W O G : Type} [AddCommGroup H] [AddCommGroup E]
  [AddCommGroup U] [AddCommGroup C] [AddCommGroup G]
  {R : Encoding (Pt H E U) W O G} {d : G} (L : Windows R d)
  (D : Cells H E U C) (T : Shifts H E U C)

abbrev Parcel := Σ i, L.M i × L.Z i
def point (a : L.Parcel) := (L.data a.1).old a.2.1 a.2.2
def nextPoint (a : L.Parcel) := (L.data a.1).new a.2.1 a.2.2

theorem on_receiver (p : Pt H E U) (a : L.Parcel) (h : L.join a = R.put p) :
    L.point a = p ∧ L.nextPoint a = R.supplier d p := by
  obtain ⟨i,m,z⟩ := a
  simp only [point,nextPoint,← L.before,← L.after,h,R.left p,Encoding.supplier,and_self]

variable [Fintype H] [Fintype E]

def joined (p : Pt H E U) (a : L.Parcel) : ℤ :=
  if L.join a = R.put p ∧ R.accept d p then
    (L.data a.1).lookup D T a.2.1 a.2.2
  else 0

theorem joined_eq (hd : d ≠ 0) (p : Pt H E U) :
    (∑ a : L.Parcel, L.joined D T p a) =
    if R.accept d p then D.vector T (D.field T p) (R.supplier d p) else 0 := by
  let a := L.join.symm (R.put p)
  have ha : L.join a = R.put p := L.join.apply_symm_apply _
  rw [Fintype.sum_eq_single a]
  · by_cases h : R.accept d p
    · obtain ⟨hp,hq⟩ := L.on_receiver p a ha
      have diff : L.nextPoint a ≠ L.point a := by rw [hp,hq]; exact R.different hd h
      rw [joined,ite_eq_left (And.intro ha h),ite_eq_left h,
        (L.data a.1).lookup_eq D T _ _ diff]
      change D.vector T (D.field T (L.point a)) (L.nextPoint a) = _
      rw [hp,hq]
    · simp [joined,h]
  · intro b hb
    exact ite_eq_right (fun w => hb (L.join.injective (w.1.trans ha.symm)))

/-- Explicit double-key sum. Each left table is shared by all right
queries of a given layout. No multiplicity or sign assumption. -/
def ledger (p : Pt H E U) : ℤ :=
  ∑ i : L.I, ∑ m : L.M i, ∑ z : L.Z i, ∑ j : E, ∑ x : Site H E,
    if (L.data i).ok D T m z j x ∧ L.join ⟨i,m,z⟩ = R.put p ∧ R.accept d p
       then D.A x * D.B ((L.data i).y z j) else 0

theorem ledger_eq (hd : d ≠ 0) (p : Pt H E U) :
    L.ledger D T p =
    if R.accept d p then D.vector T (D.field T p) (R.supplier d p) else 0 := by
  rw [← L.joined_eq D T hd p]
  unfold ledger Parcel
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => sum_congr rfl fun z _ => ?_
  by_cases h : L.join ⟨i,m,z⟩ = R.put p ∧ R.accept d p
  · simp only [joined,h,and_true,ite_true,SplitKeys.lookup]
  · simp only [joined,h,and_false,ite_false,sum_const_zero]

end Windows

namespace Cells
variable {H E U C W O K V : Type} [AddCommGroup H] [AddCommGroup E]
  [AddCommGroup U] [AddCommGroup C] [Field K] [AddCommGroup V] [Module K V]
  [Fintype H] [Fintype E] [Fintype U] [Fintype V] {s J b : ℕ}
  (D : Cells H E U C) (T : Shifts H E U C)
  (R : Encoding (Pt H E U) W O (Fin s → Grid V J)) (g : Change K V J)

theorem dictionary_recovery (L : ∀ d, Windows R d) (hb : 0 < b) (z : Site H E) (y : H) :
    let p := D.request T z y
    let v := D.vector T (D.field T p)
    R.names.folded g b v p -
      (∑ d ∈ (depth g).live b s, Names.gain g b d * (L d).ledger D T p) = D.raw z y := by
  intro p v
  have same : ∑ d ∈ (depth g).live b s, Names.gain g b d * (L d).ledger D T p =
      R.correction g b v p := by
    refine sum_congr rfl fun d hd => ?_
    rw [(L d).ledger_eq D T (mem_filter.mp hd).2.1 p,mul_ite,mul_zero]
  rw [same]
  exact D.restore T R g hb z y

end Cells
end BOne
