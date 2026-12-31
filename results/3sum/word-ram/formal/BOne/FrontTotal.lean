import BOne.RowStrings

/-! The exact integer X-score tested by the deterministic affine scan,
written as a sum over the active shifts and the physical words. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Screen
open Finset Word3.Rank Layout
variable {T I G H E U C M : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [Fintype T] [Fintype E]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  {L : Layout T I G} {s p n d : ℕ} [Fact p.Prime]
  (B : Block L H E U) {A : Finset (Fin s → G)}
  (ha : ∀ x ∈ A, -x ∈ A) (D : Input H E U C s)
  (e : SiteS H E s ≃+ Dig p d) (ell : (Fin s → U) ≃+ Dig p n)
  (f : M → Row p (d+1)) (r : Fin n → M) (last : Color H E U s →+ C)

def pointsInRow (P : Paint H E U C s) (π : (Fin s → U) →+ (Fin s → U))
    (x : Fin s → G) (w : Words T I s) : ℚ :=
  if leftTest B D P π w then
    ∑ j, if Score.post D P π (decode B (moved L x w)) j then 1 else 0
  else 0

theorem total (t : ℕ) :
    ((tests B ha D ell).supply (Menu.tests e f) r t).card =
      (∑ x ∈ A, ∑ w, pointsInRow B D (paint e ell f r last) (Menu.initials ell t) x w : ℚ) := by
  let Q := (tests B ha D ell).supply (Menu.tests e f) r t
  have e0 : (Q.card:ℚ) = ∑ w : Event L E A, if w ∈ Q then (1:ℚ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter];simp
  rw [e0,←sum_attach A,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  let P := paint e ell f r last
  let π := Menu.initials ell t
  by_cases hh : leftTest B D P π w
  · rw [pointsInRow,ite_eq_left hh]
    refine sum_congr rfl fun j _ => ?_
    have eq : (x,w,j) ∈ Q ↔ Score.post D P π (decode B (moved L x.1 w)) j :=
      (active_at D e ell f r last B ha t (x,w,j)).trans (and_iff_right hh)
    simp only [eq];rfl
  · rw [pointsInRow,ite_eq_right hh]
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    exact fun hm => hh ((active_at D e ell f r last B ha t (x,w,j)).mp hm).1

end BOne.Screen
