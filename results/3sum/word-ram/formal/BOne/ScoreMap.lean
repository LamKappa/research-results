import BOne.FrontTotal
import BOne.ScoreAxes

/-!
The first matrix sums out the local source bits. The data-dependent
coefficient of a full row stays outside this product and may depend on
every one of its letters. This separation is needed for deterministic
trials on arbitrary lists.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
open scoped Classical
namespace BOne.Score
open Finset Word3.Transform BOne.Screen
variable {T I G H E U C F : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [Fintype T] [Fintype E] [Fintype H] [Fintype U]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  [DecidableEq E] [DecidableEq U] [Fintype F]
  {L : Layout T I G} {s : ℕ} (B : Block L H E U)
  (K : Kernel (E × U) F (·+·))
  (D : Input H E U C s) (P : Paint H E U C s)
  (π : (Fin s → U) →+ (Fin s → U))

abbrev Column (L : Layout T I G) := G × L.Rows

def localMap (u : Row H F) (c : Column L) :=
  ∑ x : L.Other c.2, spike K u (B.decode.point (L.move c.1 (L.word c.2 x)))

def coeff (u : Fin s → Row H F) (d : Fin s → G) (r : Fin s → L.Rows) :=
  ∏ i, localMap B K (u i) (d i,r i)

omit [Fintype H] [Fintype E] [Fintype U] [Fintype T] in
theorem collapse (u : Fin s → Row H F) (d : Fin s → G) (r : Fin s → L.Rows) :
    coeff B K u d r =
      ∑ x : (i : Fin s) → L.Other (r i),
        ∏ i, spike K (u i) (points s (decode B (moved L d (L.layoutWords r x))) i) := by
  unfold coeff localMap
  rw [Fintype.prod_sum]
  rfl

omit [Fintype T] in
theorem gate (hπ : ∀ x, π (π x) = π x) (d : Fin s → G) (r : Fin s → L.Rows) :
    (∑ x : (i : Fin s) → L.Other (r i), pointsInRow B D P π d (L.layoutWords r x)) =
      ∑ u, scalar K D P π u *
        ((if leftTest B D P π (L.blankRow r) then (1:ℚ) else 0) * coeff B K u d r) := by
  by_cases h : leftTest B D P π (L.blankRow r)
  · have yes (x : (i : Fin s) → L.Other (r i)) :=
      (rows_only B D P π r x).mpr h
    simp only [pointsInRow,yes,ite_true,h,one_mul,supplier_letters K D P π hπ]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [collapse,mul_sum]
  · have no (x : (i : Fin s) → L.Other (r i)) :=
      mt (rows_only B D P π r x).mp h
    simp only [pointsInRow,ite_eq_right h,ite_eq_right (no _),zero_mul,mul_zero,sum_const_zero]

theorem per_shift (hπ : ∀ x, π (π x) = π x) (d : Fin s → G) :
    ∑ w, pointsInRow B D P π d w =
      ∑ u, scalar K D P π u * (∑ r : Fin s → L.Rows,
        (if leftTest B D P π (L.blankRow r) then (1:ℚ) else 0) * coeff B K u d r) := by
  rw [← Equiv.sum_comp (L.piSplit s),Fintype.sum_sigma]
  change ∑ r : Fin s → L.Rows, (∑ x : (i : Fin s) → L.Other (r i),
    pointsInRow B D P π d (L.layoutWords r x)) = _
  simp_rw [gate B K D P π hπ d]
  rw [sum_comm]
  simp only [mul_sum]

variable [Fintype G]
def feed (A : Finset (Fin s → G)) (c : Fin s → Column L) : ℚ :=
  if (fun i => (c i).1) ∈ A ∧ leftTest B D P π (L.blankRow fun i => (c i).2) then 1 else 0

def axis {X Y : Type} [Fintype X] (M : Y → X → ℚ) (x : (Fin s → X) → ℚ)
    (y : Fin s → Y) : ℚ := ∑ z, x z * ∏ i, M (y i) (z i)

omit [Fintype E] [Fintype H] [Fintype U] in
theorem input (A : Finset (Fin s → G)) (u : Fin s → Row H F) :
    axis (localMap B K) (feed B D P π A) u =
      ∑ d ∈ A, ∑ r : Fin s → L.Rows,
        (if leftTest B D P π (L.blankRow r) then (1:ℚ) else 0) * coeff B K u d r := by
  rw [axis,←Equiv.sum_comp (zip G L.Rows s),Fintype.sum_prod_type]
  conv_rhs => rw [←inter_univ A,inter_comm,← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ∈ A
  · simp [feed,zip,hd,coeff]
  · simp [feed,zip,hd]

theorem transform (hπ : ∀ x, π (π x) = π x) (A : Finset (Fin s → G)) :
    ∑ d ∈ A, ∑ w, pointsInRow B D P π d w =
      ∑ u, scalar K D P π u * axis (localMap B K) (feed B D P π A) u := by
  simp_rw [per_shift B K D P π hπ]
  rw [sum_comm]
  simp only [input,mul_sum]

end BOne.Score
