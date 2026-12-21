import Word3.Load
import Word3.Alphabet
import Word3.CoreTable

/-! Exact rectangular budgets for the rational interpolation variant.
The common block has M = 640000 k bits. Overhead counts both rounding
and the enlarged coefficient axis. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Dims
open Orbit Contraction Transform

def aLen (p k : ℕ) := Nat.clog p (2^(39328*k))
def bLen (p k : ℕ) := Nat.clog p (2^(143200*k))
def loss (p : ℕ) := Nat.clog 2 (5120000*p^4)
def extra (p k : ℕ) := aLen p k + bLen p k + loss p

abbrev Band (p k : ℕ) := TagSpace p k × DirectEnd p k
abbrev BandFreq (p k : ℕ) :=
  (Fin (aLen p k) → Fin (width p)) × (Fin (bLen p k) → Fin (width p))
abbrev Head (p k : ℕ) := HeaderSpace p k
abbrev Leaf (p k : ℕ) := SourceEnd p k
abbrev Full (p k : ℕ) := Head p k × Leaf p k
abbrev Rest (p k : ℕ) := Fin (repMax p k)

def sz (p k : ℕ) [NeZero p] :=
  shape (Head p k) (BandFreq p k) (Label k) (Leaf p k) (Rest p k) (Full p k)

def digitKernel (p k : ℕ) [NeZero p] :
    Kernel (Band p k) (BandFreq p k) (· + ·) :=
  (digits p (aLen p k)).pair (digits p (bLen p k))

theorem digit_map (p k : ℕ) [NeZero p] : Nonempty (Banks.Map (digitKernel p k)) := by
  obtain ⟨M⟩ := Banks.exists_prime_map p
  exact ⟨(M.axes (Fin (aLen p k))).tensor (M.axes (Fin (bLen p k)))⟩

variable {p k : ℕ} [hp : Fact p.Prime]

theorem cover_loss (p : ℕ) : 5120000*p^4 ≤ 2^loss p := Nat.le_pow_clog (by decide) _

theorem loss2 (p : ℕ) [NeZero p] : p^2 ≤ 2^loss p := by
  have hl := Nat.pow_le_pow_right (NeZero.pos p) (by decide : 2 ≤ 4)
  exact hl.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans (cover_loss p))

theorem width_bound (p k : ℕ) [NeZero p] :
    Fintype.card (BandFreq p k) ≤ 2^(aLen p k + bLen p k) * Fintype.card (Band p k) := by
  rw [Fintype.card_prod, Fintype.card_prod, pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul (coordinate_size p (aLen p k)) (coordinate_size p (bLen p k))

theorem dims (hp4 : 4 < p) (k : ℕ) : Format.Fits (sz p k) (16*k) (extra p k) := by
  have h := fixed_sizes hp4 k
  have e : p ≤ 2 ^ extra p k := by
    unfold extra
    have eq : p ≤ p^2 := by simpa using Nat.pow_le_pow_right hp.out.pos (by decide : 1 ≤ 2)
    exact (eq.trans (loss2 _)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have e2 : p^2 ≤ 2^extra p k :=
    (loss2 p).trans (Nat.pow_le_pow_right (by decide) (by unfold extra; omega))
  constructor
  · exact h.head'.trans ((Nat.mul_le_mul_right _ e).trans_eq (by rw [←pow_add]; congr 1; omega))
  · have t := (slice_card hp4 (143200*k)).2
    have ℓ := width_bound p k
    conv_rhs at ℓ => rw [Fintype.card_prod]
    refine (ℓ.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.tag' t))).trans ?_
    calc
      _ = (2^(aLen p k + bLen p k) * p^2) * 2^(39328*k+143200*k) := by rw [pow_add 2 (39328*k)]; ring
      _ ≤ (2^(aLen p k + bLen p k) * 2^loss p) * 2^(39328*k+143200*k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (loss2 _))
      _ = _ := by rw [←pow_add,←pow_add]; congr 1; unfold extra; omega
  · change Fintype.card (ShiftBits k × Tag k) ≤ _
    rw [Fintype.card_prod, binary_card,binary_card,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact h.src'.trans ((Nat.mul_le_mul_right _ e).trans_eq (by rw [←pow_add]; congr 1; omega))
  · change Fintype.card (Fin (repMax p k)) ≤ _
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_right (2^(397408*k)) (cover_loss p)).trans (by
      rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold extra; omega))
  · change Fintype.card (Head p k × Leaf p k) ≤ _
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul h.head' h.src').trans ?_
    rw [mul_mul_mul_comm, ← sq, ←pow_add]
    exact (Nat.mul_le_mul_right _ e2).trans_eq (by rw [←pow_add]; congr 1; omega)

end Word3.Dims
