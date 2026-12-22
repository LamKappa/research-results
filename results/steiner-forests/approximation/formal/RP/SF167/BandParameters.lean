import RP.SF167.PublicBands
import RP.SF167.DispatchedBook
namespace R67.Parcel.Bucket
noncomputable section
open Finset Net
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ}


variable {C : Dial}
def top (C : Dial) (p : V → ℚ) (L : Finset V) := 4*(C.lamp.radius*peak p L)
def space (C : Dial) := C.sizes.size
def lengthBound (C : Dial) := 4*(space C*Sweep.width)+1
def window (C : Dial) := C.sizes.len

omit [DecidableEq V] in
theorem top_nn (C : Dial) (p : V → ℚ) (L : Finset V) : 0 ≤ top C p L :=
  mul_nonneg (by norm_num) (mul_nonneg C.lamp.radius_pos.le (peak_nn _ _))

theorem enough_space (C : Dial) : ratio C*C.lamp.density ≤ space C :=
  C.sizes.count

namespace Stride
variable (h : Stride C p L H)
include h

omit [DecidableEq V] in
theorem levy (hy : y ∈ H) : 4*top C p L ≤ allowanceRate p y := by
  have h1 : 16*C.lamp.radius ≤ prec*gap C := C.next
  have h2 := h.dist.price h.pos hy
  unfold top allowanceRate
  linarith only [mul_le_mul_of_nonneg_right h1 (peak_nn p L),
    mul_le_mul_of_nonneg_left h2 eps_strict.le]

omit [DecidableEq V] in
theorem cap_pos (hh : H.Nonempty) : 0 < peak p H := by
  obtain ⟨y,hy⟩ := hh
  exact (h.pos _ hy).trans_le (le_peak _ hy)

omit [DecidableEq V] in
theorem gap_price (hh : H.Nonempty) : 10*peak p L ≤ peak p H := by
  obtain ⟨y,hy⟩ := hh
  exact (mul_le_mul_of_nonneg_right (gap_parts C).2 (peak_nn _ _)).trans
    ((h.dist.price h.pos hy).trans (le_peak _ hy))

omit [DecidableEq V] in
theorem strict_price (hh : H.Nonempty) : peak p L < peak p H := by
  linarith only [h.gap_price hh,h.cap_pos hh]

theorem peak_eq (hh : H.Nonempty) : peak p (L ∪ H) = peak p H := by
  apply le_antisymm
  · exact peak_le (peak_nn _ _) (fun i hi =>
      (mem_union.mp hi).elim (fun h' => (le_peak _ h').trans (h.strict_price hh).le)
        (fun h' => le_peak _ h'))
  exact peak_le (peak_nn _ _) (fun _ hi => le_peak _ (mem_union_right _ hi))

theorem top_eq (hh : H.Nonempty) : top C p (L ∪ H) = top C p H := by rw [top,h.peak_eq hh];rfl

omit [DecidableEq V] in
theorem rate (hh : H.Nonempty) : top C p L ≤ 2*(C.lamp.radius*peak p H) := by
  unfold top
  linarith only [mul_le_mul_of_nonneg_left (h.gap_price hh) C.lamp.radius_pos.le,
    mul_nonneg C.lamp.radius_pos.le (peak_nn p L)]
end Stride

theorem window_pay (C : Dial) {z : ℚ} (hz : 0 ≤ z) :
    2*(C.lamp.radius*z) ≤ (window C:ℚ)*(prec*z/ratio C) := by
  have he : 2*C.lamp.radius*ratio C/prec ≤ (window C:ℚ) := C.sizes.ready
  rw [div_le_iff₀ eps_strict] at he
  rw [←mul_div_assoc,le_div_iff₀ (ratio_pos C)]
  linarith only [mul_le_mul_of_nonneg_right he hz]

def layer (h : Stride C p L H) (hh : H.Nonempty) : Level H (allowanceRate p) (top C p L) where
  radius := C.lamp.radius*peak p H
  rent := prec*peak p H/ratio C
  mem := window C
  width := space C
  legs := lengthBound C
  nonnegative := mul_nonneg C.lamp.radius_pos.le (peak_nn _ _)
  gap := h.rate hh
  base := div_nonneg (mul_nonneg eps_strict.le (peak_nn _ _)) (ratio_pos _).le
  full := by
    intro i hi
    rw [div_le_iff₀ (ratio_pos C)]
    unfold allowanceRate
    linarith only [mul_le_mul_of_nonneg_left (h.within i hi) eps_strict.le]
  distance := window_pay C (peak_nn _ _)
  room _ hi := h.levy hi
  positive := Nat.succ_pos _

def primitive {I E D : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq I]
    (g : Net V E D) (a : I → Pouch D) (y : I → ℚ) (C : Dial)
    (L S : Finset I) (q : V → V → ℚ) :=
  pieces g a S q (top C y L) (C.lamp.radius*peak y S) (space C) (lengthBound C)

end
end R67.Parcel.Bucket
