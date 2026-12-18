import RP.SF85.Constants
/-! §5. No continuum limit: telescope the exact 19306 prices. -/
namespace R85
noncomputable section

def levels : ℕ := 19306
def rateAt (i : ℕ) : ℚ := z + i * Δ
def haltWeight : ℚ := 2 * (1-z) / (1-Δ)
def quoteSlack : ℚ := 9/100000

theorem rateAt_start : rateAt 0 = z := by simp [rateAt]
theorem rateAt_last : rateAt levels = 1 := by norm_num [rateAt,levels,Δ,z]
theorem rateAt_step (i : ℕ) : rateAt (i+1) = rateAt i + Δ := by
  unfold rateAt
  push_cast
  ring
theorem rateAt_pos (i : ℕ) : 0 < rateAt i := by unfold rateAt z Δ; positivity

/-- V includes both the retained virtual edges and the maximum per component. -/
structure PricePath (Y Z : ℚ) where
  C : ℕ → ℚ
  V : ℕ → ℚ
  marks : ℕ → ℚ
  start : C 0 + z * V 0 ≤ 2*z*Y
  terminal : Z ≤ C levels + V levels
  refund : ∀ i < levels, C i/(2*rateAt i) + V i ≤ marks i
  step : ∀ i < levels, C (i+1) + rateAt (i+1) * V (i+1) ≤ C i + rateAt (i+1)*V i

namespace PricePath
variable {Y Z T L : ℚ} (a : PricePath Y Z)
def admissible (T L : ℚ) : Prop :=
  ∀ i < levels, a.marks i ≤ T / rateAt i + L + quoteSlack * Y
def height (i : ℕ) := a.C i + rateAt i * a.V i

theorem one_step (h : a.admissible T L) (i : ℕ) (hi : i < levels) :
    rateAt i * a.height (i+1) ≤
    (rateAt i - Δ) * a.height i + 2*Δ*(T+rateAt i*(L+quoteSlack*Y)) := by
  have ht := rateAt_pos i
  have hd : 0 < Δ := by norm_num [Δ]
  have hh := (a.refund i hi).trans (h i hi)
  have hm : a.C i + 2 * rateAt i * a.V i ≤
      2*T + 2*rateAt i*(L+quoteSlack*Y) := by
    field_simp at hh
    linarith
  have hs : a.height (i+1) ≤ a.height i + Δ * a.V i := by
    unfold height
    have hx := a.step i hi
    rw [rateAt_step] at hx ⊢
    linarith
  have h' := mul_le_mul_of_nonneg_left hm hd.le
  have h'' := mul_le_mul_of_nonneg_left hs ht.le
  unfold height at h'' ⊢
  linarith only [h',h'']

theorem telescope (h : a.admissible T L) (n : ℕ) (hn : n ≤ levels) :
    (rateAt n-Δ)*a.height n ≤ 2*z*(z-Δ)*Y + 2*(rateAt n-z)*T +
      (rateAt n*(rateAt n-Δ)-z*(z-Δ))*(L+quoteSlack*Y) := by
  induction n with
  | zero =>
    unfold height
    rw [rateAt_start]
    have hz : 0 ≤ z-Δ := by norm_num [z,Δ]
    linarith only [mul_le_mul_of_nonneg_left a.start hz]
  | succ n ih =>
    have h₀ := ih (Nat.le_of_succ_le hn)
    have h₁ := a.one_step h n hn
    rw [rateAt_step]
    linarith only [h₀,h₁]

theorem bound (h : a.admissible T L) (hy : 0 ≤ Y) (hl : L ≤ Y) :
    Z ≤ 2*u*Y + haltWeight*T + k*L + quoteSlack*k*Y := by
  have hn := a.telescope h levels le_rfl
  unfold height at hn
  rw [rateAt_last,one_mul] at hn
  have hz : 0 ≤ 1-Δ := by norm_num [Δ]
  have he := mul_le_mul_of_nonneg_left a.terminal hz
  unfold z Δ quoteSlack at hn
  unfold Δ at he
  unfold u haltWeight k z Δ quoteSlack
  linarith only [hn,he,hy,hl]

end PricePath
end
end R85
