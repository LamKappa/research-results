import BOne.Format

/-!
Long factor first, as in Alman–Conner–Michałek–Vassilevska Williams,
2612.05793v1, Theorem 1.2. Only the rational isosceles acute subcase
with positive integral exponents is at issue here. No field change.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 610000
namespace BOne
open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Foundation

namespace Acute
def diameter (a b : ℝ) : ℝ := 2*b^2 / Real.sqrt (4*b^2-a^2)

def area (a b : ℝ) : ℝ := (a/4) * Real.sqrt (4*b^2-a^2)

theorem by_area {a b : ℝ} (ha : 0 < a) :
    a*b*b / (2*area a b) = diameter a b := by
  unfold area diameter
  rw [show 2*(a/4*Real.sqrt (4*b^2-a^2)) = a/2 * Real.sqrt (4*b^2-a^2) by ring,
    show a*b*b = a/2 * (2*b^2) by ring,mul_div_mul_left _ _ (by positivity : a/2 ≠ 0)]

variable {X Y Z : Type} {F : Type} [Field F]

def swap (T : Tensor F X Y Z) : Tensor F Y X Z := fun y x z => T x y z

theorem swap_le {T : Tensor F X Y Z} {r : ℕ} (h : Tensor.RankAtMost T r) :
    Tensor.RankAtMost (swap T) r := by
  obtain ⟨u,v,w,he⟩ := h
  refine ⟨v,u,w,?_⟩
  rw [he]
  funext y x z
  unfold swap
  apply Finset.sum_congr rfl
  intro i _
  unfold Tensor.rankOne
  ring

variable [Fintype X] [Fintype Y]

theorem rank_swap (T : Tensor F X Y Z) : tensorRank (swap T) = tensorRank T :=
  le_antisymm (tensorRank_le_of_rankAtMost (swap_le (rankAtMost_tensorRank T)))
    (tensorRank_le_of_rankAtMost (swap_le (rankAtMost_tensorRank (swap T))))

theorem exchange (T : Tensor F X Y Z) : asymptoticRank (swap T) = asymptoticRank T := by
  unfold asymptoticRank
  apply iInf_congr
  intro k
  rw [show Tensor.power (swap T) (k+1) = swap (Tensor.power T (k+1)) from rfl,rank_swap]

end Acute

def AcuteBound : Prop :=
  ∀ (n a b : ℕ), 2 ≤ n → 0 < b → b ≤ a → a^2 < 2*b^2 →
    ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor ℚ X Y Z),
      Fintype.card X ≤ n^a → Fintype.card Y ≤ n^b → Fintype.card Z ≤ n^b →
        asymptoticRank T ≤ (n:ℝ)^Acute.diameter a b

open Seven
private theorem volume_eq (a k : ℕ) : volume a k = (2^k)^a := by
  rw [volume,←pow_mul,Nat.mul_comm a k]

theorem AcuteBound.specialize (h : AcuteBound) {p m J b : ℕ} [Fact p.Prime]
    (T : Seven.Certificate p m J b) (hj : 155887202 ≤ J) : T.Rectangular := by
  obtain ⟨hi,ho⟩ := T.dimensions hj
  rw [volume_eq] at hi ho
  have hk : 0 < length p m*J := Nat.mul_pos (by have := T.slack.large;omega) T.posJ
  have hn : 2 ≤ (2:ℕ)^(length p m*J) :=
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hk)
  have hc := h _ longBits shortBits hn (by decide) region.1 region.2.1
    (Acute.swap T.array) ho hi hi
  rw [Acute.exchange,Nat.cast_pow,Nat.cast_ofNat] at hc
  exact hc

end BOne
