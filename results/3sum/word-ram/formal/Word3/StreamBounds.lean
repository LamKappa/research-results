import Word3.StreamRun

/-!
One contiguous caller layout. Three padded vectors are shared, independent
of F. All F persistent rows are stored at their own compact radices.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {a b c R d F N t u v f w X Y : ℕ} {T : Spec a b c R}

def leftBase (R d : ℕ) := 29+3*R^d
def rightBase (R d F a : ℕ) := leftBase R d + F*a^d
def outBase (R d F a b : ℕ) := rightBase R d F a + F*b^d

def space (R d F a b c : ℕ) := 29 + 3*R^d + F*(a^d+b^d+c^d)

def windowFactor (R : ℕ) := 320 + 3*(218+digitCost R) + batchFactor R

theorem packed_layout (R a b c d F : ℕ) :
    Layout (space R d F a b c) 29 (leftBase R d) (rightBase R d F a)
      (outBase R d F a b) a b c R d F := by
  unfold space outBase rightBase leftBase
  rw [Nat.mul_add F, Nat.mul_add F]
  constructor
  · unfold Buffer; omega
  · unfold Above boundary; omega
  · unfold Above boundary; omega
  · unfold Above boundary; omega
  · unfold Far; omega
  · unfold Far; omega

theorem space_bound {A : ℕ} (ha : a ≤ A) (hb : b ≤ A) (hc : c ≤ A) (R d F : ℕ) :
    space R d F a b c ≤ 29+3*R^d + 3*F*A^d := by
  have h₁ := Nat.pow_le_pow_left ha d
  have h₂ := Nat.pow_le_pow_left hb d
  have h₃ := Nat.pow_le_pow_left hc d
  rw [space, show 3*F*A^d = F*(3*A^d) by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem transfer_bound (hR : 1 < R) (ha : a ≤ R) (d : ℕ) :
    transferCost a d ≤ (218+digitCost R) * ((d+1)*R^d) := by
  have hpow := Nat.pow_le_pow_left ha d
  have hpos := Nat.one_le_pow d R (by omega)
  have hcost : 198+d*digitCost a ≤ (198+digitCost R)*(d+1) := by
    have h := Nat.mul_le_mul_left d (show digitCost a ≤ digitCost R by unfold digitCost; omega)
    rw [Nat.mul_succ, Nat.add_mul 198, Nat.mul_comm (digitCost R) d]
    omega
  have h₁ := Nat.mul_le_mul hpow hcost
  rw [Nat.mul_comm (R^d) _, Nat.mul_assoc] at h₁
  have h₂ : 1 ≤ (d+1)*R^d := Nat.mul_pos (by omega) hpos
  rw [transferCost, show 218+digitCost R = 20+(198+digitCost R) by omega,
    Nat.add_mul 20 (198+digitCost R)]
  omega

theorem Spec.window_bound (T : Spec a b c R) (hR : 1 < R) (d : ℕ) :
    T.windowCost d+125 ≤ windowFactor R * ((d+1)*R^d) := by
  have h₁ := transfer_bound hR (radix_le T.left) d
  have h₂ := transfer_bound hR (radix_le T.right) d
  have h₃ := transfer_bound hR (radix_le T.result) d
  have ht := T.mode.tick_bound hR d
  rw [Nat.mul_assoc] at ht
  have hN : R^d ≤ (d+1)*R^d := by rw [Nat.succ_mul]; omega
  have hpos := Nat.one_le_pow d R (by omega)
  rw [windowFactor, Nat.add_mul _ (batchFactor R), Nat.add_mul 320,
    Nat.mul_assoc 3 (218+digitCost R)]
  unfold Spec.windowCost expandCost
  omega

theorem Spec.ticks_bound (T : Spec a b c R) (hR : 1 < R) (d F : ℕ) :
    T.ticks d F ≤ 196+90*d+F*(windowFactor R*((d+1)*R^d)) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (T.window_bound hR d)) _

theorem Spec.ticks_coarse (T : Spec a b c R) (hR : 1 < R) (d F : ℕ) :
    T.ticks d F ≤ (196+windowFactor R)*(F+1)*(d+1)*R^d := by
  apply (T.ticks_bound hR d F).trans
  have hN := Nat.one_le_pow d R (by omega)
  have hx : d+1 ≤ (d+1)*R^d := by simpa using Nat.mul_le_mul_left (d+1) hN
  have hh : F*(windowFactor R*((d+1)*R^d)) + 196*((d+1)*R^d) ≤
      (196+windowFactor R)*(F+1)*(d+1)*R^d := by
    rw [show (196+windowFactor R)*(F+1)*(d+1)*R^d =
      F*(windowFactor R*((d+1)*R^d)) + 196*((d+1)*R^d) +
      (196*F+windowFactor R)*((d+1)*R^d) by ring]
    exact Nat.le_add_right _ _
  omega

def Spec.width (T : Spec a b c R) (t f u v : ℕ) :=
  6+t+f+bits T.program.size+T.mode.exp t u v

theorem space_le_power (T : Spec a b c R) (hN : 2 ≤ N)
    (hlen : R^d ≤ N^t) (hF : F ≤ N^f) :
    space R d F a b c ≤ N^(6+(t+f)) := by
  have hpos : 1 ≤ N^t := Nat.one_le_pow _ _ (by omega)
  have hpos' : 1 ≤ N^f := Nat.one_le_pow _ _ (by omega)
  have hmul : N^t ≤ N^(t+f) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : F*R^d ≤ N^(t+f) := by
    rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul hlen hF
  apply (space_bound (radix_le T.left) (radix_le T.right) (radix_le T.result) R d F).trans
  rw [Nat.pow_add N 6, Nat.mul_assoc 3 F]
  have hmax := Nat.mul_le_mul_right (N^(t+f)) (Nat.pow_le_pow_left hN 6)
  omega

theorem Spec.width_ok (T : Spec a b c R) (hN : 2 ≤ N) (hR : 1 < R)
    (hlen : R^d ≤ N^t) (hF : F ≤ N^f) (hX : X ≤ N^u) (hY : Y ≤ N^v)
    (hw : N^T.width t f u v ≤ w) :
    T.program.size ≤ w ∧ space R d F a b c ≤ w ∧ F ≤ w ∧ T.mode.Fits w d X Y := by
  have he : ∀ j ≤ T.width t f u v, N^j ≤ w :=
    fun _ hj => (Nat.pow_le_pow_right (by omega) hj).trans hw
  exact ⟨(fixed_le hN _).trans (he _ (by unfold width; omega)),
    (space_le_power T hN hlen hF).trans (he _ (by unfold width; omega)),
    hF.trans (he _ (by unfold width; omega)),
    T.mode.exp_fits hR hN hlen hX hY (he _ (by unfold width; omega))⟩

end Word3.Stream
