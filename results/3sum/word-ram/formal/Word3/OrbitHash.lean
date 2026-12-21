import Word3.OrbitCollision
import Mathlib.LinearAlgebra.Prod

/-!
The common weight projection and the independent residual projections are
actual matrices over ZMod p. The first coordinate is shared by both sides
and is invariant along an orbit. Linearity holds on all bit vectors.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped BigOperators

variable {G H A : Type*} (p : ℕ) [Fact p.Prime]
variable [AddCommGroup H] [AddCommGroup A] [Module (ZMod p) H] [Module (ZMod p) A]

def vector (w : Word G) : G × Slot → ZMod p := fun gi => if w gi.1 gi.2 then 1 else 0

def weights (w : Word G) : G → ZMod p := fun g => (groupWt w g : ZMod p)

def total : (G × Slot → ZMod p) →ₗ[ZMod p] (G → ZMod p) where
  toFun u g := ∑ i, u (g,i)
  map_add' x y := by funext g; simp [sum_add_distrib]
  map_smul' a x := by funext g; simp [mul_sum]

theorem total_vector (w : Word G) : total p (vector p w) = weights p w := by
  funext g
  change (∑ i : Slot, if w g i then (1:ZMod p) else 0) = ((wt (w g) : ℕ) : ZMod p)
  exact Finset.sum_boole _ _

theorem vector_inj : Function.Injective (vector p : Word G → G × Slot → ZMod p) := by
  intro w v h
  funext g i
  have hh := congrFun h (g,i)
  cases hw : w g i <;> cases hv : v g i <;> simp [vector,hw,hv] at hh ⊢

theorem weights_inj (hp : 4 < p) {w v : Word G} (h : weights p w = weights p v) :
    groupWt w = groupWt v := by
  funext g
  have hh := congrArg ZMod.val (congrFun h g)
  unfold weights groupWt at hh
  unfold groupWt
  rwa [ZMod.val_natCast_of_lt ((wt_le (w g)).trans_lt hp),
    ZMod.val_natCast_of_lt ((wt_le (v g)).trans_lt hp)] at hh

variable [Fintype G]

def header (P : G → H) (w : Word G) : H := matrix P (weights p w)

def hashWord (P : G → H) (R : G × Slot → A) (w : Word G) : H × A :=
  (header p P w, matrix R (vector p w))

def maps (P : G → H) (R : G × Slot → A) :
    (G × Slot → ZMod p) →ₗ[ZMod p] (H × A) :=
  ((matrix P).comp (total p)).prod (matrix R)

theorem hash_linear (P : G → H) (R : G × Slot → A) (w : Word G) :
    hashWord p P R w = maps p P R (vector p w) := by
  change (matrix P (weights p w),_) = (matrix P (total p (vector p w)),_)
  rw [total_vector]

theorem header_move {k : ℕ} (P : G → H) (R : Code G k) (y : ShiftBits k) (w : Word G) :
    header p P (move R y w) = header p P w := by
  unfold header
  congr 1
  funext g
  simp [weights,move,wt_preserved]

variable {k : ℕ}

def encode (P : G → H) (R : G × Slot → A) (src : Bool) (s : Layout G k) (w : Word G) : H × A :=
  hashWord p P R (side src s w)

theorem header_split (P : G → H) (s : Layout G k) (w : Word G) :
    header p P w = header p P (side false s w) + header p P (side true s w) := by
  unfold header
  rw [←map_add]
  congr 1
  funext g
  change (wt (w g) : ZMod p) =
    (singleWeight false (s.val g) (w g) : ZMod p) + (singleWeight true (s.val g) (w g) : ZMod p)
  rw [← Nat.cast_add,wt_sum]

theorem split_any (P : G → H) (R : G × Slot → A) (src : Bool) (s : Layout G k)
    (w : Word G) (u v : G × Slot → ZMod p) (h : vector p (side src s w) = u+v) :
    encode p P R src s w = maps p P R u + maps p P R v := by
  rw [encode,hash_linear,h,map_add]

variable [DecidableEq G] [Fintype H] [Fintype A]

theorem hash_collision (hp : 4 < p) (v w : Word G) :
    (𝔼 P : G → H, 𝔼 R : G × Slot → A, flag (hashWord p P R v = hashWord p P R w)) ≤
      flag (v=w) + flag (groupWt v = groupWt w) / Fintype.card A +
        1 / ((Fintype.card H:ℝ) * Fintype.card A) := by
  have he (P : G → H) (R : G × Slot → A) :
      flag (hashWord p P R v = hashWord p P R w) =
        flag (matrix P (weights p v) = matrix P (weights p w)) *
        flag (matrix R (vector p v) = matrix R (vector p w)) := by
    rw [hashWord,hashWord,Prod.mk.injEq,flag_mul]
    rfl
  simp only [he,←mul_expect,←expect_mul]
  by_cases hv : v = w
  · subst v
    simp only [flag_yes,Fintype.expect_const,one_mul]
    have ht : 0 ≤ 1/(Fintype.card A:ℝ) := by positivity
    have hp' : 0 ≤ 1/((Fintype.card H:ℝ)*Fintype.card A) := by positivity
    linarith only [ht,hp']
  rw [matrix_collision (V:=A) ((vector_inj p).ne hv),flag_no hv,zero_add]
  by_cases hh : groupWt v = groupWt w
  · have hw : weights p v = weights p w := by unfold weights; rw [hh]
    rw [hw,flag_yes hh]
    simp only [flag_yes,Fintype.expect_const,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  · rw [matrix_collision (V:=H) (show weights p v ≠ weights p w from fun h => hh (weights_inj p hp h)),
      flag_no hh,zero_div,zero_add,div_mul_div_comm,one_mul]

end Word3.Orbit
