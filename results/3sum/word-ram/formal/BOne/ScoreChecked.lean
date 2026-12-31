import BOne.ScoreScalar
import BOne.LinearTile

/-! Integer dot product, common denominator and connection to ANY
tested row, not just the selected one. There is no assumption about
which partial-prefix tests are passed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Score
open Finset Word3.Transform BOne.Screen
variable {T I G H E U C F M : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [Fintype T] [Fintype E] [Fintype H] [Fintype U] [Fintype G]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  [DecidableEq E] [DecidableEq U] [Fintype F]
  {L : Layout T I G} {a c p n d : ℕ} [Fact p.Prime] (B : Block L H E U)
  (K : Kernel (E × U) F (·+·))

structure Fixed where
  integral : Integral K
  scale : ℕ
  hscale : 0 < scale
  matrix : Row H F → Column L → ℤ
  exact : ∀ i j, (matrix i j:ℚ) = scale * localMap B K i j

theorem fixed : Nonempty (Fixed B K) := by
  obtain ⟨k,hk,q,hq⟩ := Word3.Denom.clear2 (localMap B K)
  exact ⟨⟨(integral_exists K).some,k,hk,q,hq⟩⟩

namespace Fixed
variable {B K} (R : Fixed B K) (A : Finset (Fin (a+c) → G))
  (D : Input H E U C (a+c)) (P : Paint H E U C (a+c))
  (π : (Fin (a+c) → U) →+ (Fin (a+c) → U))

def factor (s : ℕ) := R.integral.u^s * R.integral.u^s * R.scale^s

def total (a c : ℕ) (A : Finset (Fin (a+c) → G))
    (D : Input H E U C (a+c)) (P : Paint H E U C (a+c))
    (π : (Fin (a+c) → U) →+ (Fin (a+c) → U)) :=
  Tile.dot R.matrix a c (intFeed B D P π A) (intScalar R.integral D P π)

theorem normalized (h : ∀ x, π (π x) = π x) :
    (R.total a c A D P π : ℚ) =
      (R.factor (a+c):ℚ) * ∑ d ∈ A, ∑ w, pointsInRow B D P π d w := by
  rw [transform B K D P π h,total]
  have e := Tile.scaled_dot R.matrix R.exact (feed_eq B D P π A)
    (scalar_eq R.integral D P π)
  rw [e]
  simp only [factor,Nat.cast_mul,Nat.cast_pow]

theorem count (ha : ∀ x ∈ A, -x ∈ A)
    (e : SiteS H E (a+c) ≃+ Word3.Rank.Dig p d)
    (ell : (Fin (a+c) → U) ≃+ Word3.Rank.Dig p n)
    (f : M → Word3.Rank.Row p (d+1)) (r : Fin n → M) (t : ℕ)
    (last : Color H E U (a+c) →+ C) :
    R.total a c A D (paint e ell f r last) (Menu.initials ell t) / (R.factor (a+c):ℤ) =
      (((tests B ha D ell).supply (Menu.tests e f) r t).card : ℤ) := by
  have hq := R.normalized A D (paint e ell f r last) (Menu.initials ell t) (Menu.idempotent ell t)
  rw [← Screen.total B ha D e ell f r last t] at hq
  have he : R.total a c A D (paint e ell f r last) (Menu.initials ell t) =
      (R.factor (a+c):ℤ) * ((tests B ha D ell).supply (Menu.tests e f) r t).card := by
    exact_mod_cast hq
  have hp : 0 < R.factor (a+c) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos R.integral.hu) (Nat.pow_pos R.integral.hu))
      (Nat.pow_pos R.hscale)
  rw [he]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne')

end Fixed
end BOne.Score
