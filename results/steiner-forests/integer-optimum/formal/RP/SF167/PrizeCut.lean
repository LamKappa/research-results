import RP.SF167.QuoteChoice
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {b' : V → ℚ} {t Y : ℚ} {N : Finset E}


def less (t : ℚ) (d : V → ℚ) (v : V) := max 0 (d v-t)
omit [DecidableEq V] [Fintype V] in
theorem less_nn (t : ℚ) (d : V → ℚ) (v : V) : 0 ≤ less t d v := le_max_left _ _
omit [DecidableEq V] [Fintype V] in
theorem less_le (ht : 0 ≤ t) (hd : ∀ v, 0 ≤ d v) (v : V) : less t d v ≤ d v :=
  max_le (hd _) (sub_le_self _ ht)

omit [DecidableEq V] [Fintype V] in
theorem gain_net (ht : 0 ≤ t) (h : g.Gain N (less t d) C S) :
    g.bill C + t < (∑ v ∈ S, d v) - peak d S := by
  obtain ⟨_,_,hp,hc⟩ := h
  have h2 : 2 ≤ S.card := by
    by_contra! he
    have hm := peak_one (less t d) (Subset.refl S) (show S.card ≤ 1 by omega)
    linarith only [hm,hc,g.bill_nn C]
  have he (v : V) (hv : v ∈ S) : less t d v = d v - t :=
    max_eq_right (le_of_not_gt (fun hn => (hp v hv).ne (max_eq_left hn.le).symm))
  have hpeak : peak d S ≤ peak (less t d) S + t := by
    apply peak_le (add_nonneg (peak_nn _ _) ht)
    intro v hv
    have hle := le_peak (less t d) hv
    rw [he v hv] at hle
    linarith only [hle]
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul] at hc
  have h2' : (2 : ℚ) ≤ S.card := by exact_mod_cast h2
  linarith only [hc,hpeak,mul_le_mul_of_nonneg_right h2' ht]

def allowance (V : Type) [Fintype V] (Y : ℚ) := Δ*Y / (Fintype.card V:ℚ)

theorem allowance_nn (V : Type) [Fintype V] (hy : 0 ≤ Y) : 0 ≤ allowance V Y := by
  unfold allowance Δ
  positivity

omit [DecidableEq V] in
theorem lost (d : V → ℚ) (hy : 0 ≤ Y) :
    (∑ v, d v) ≤ (∑ v, less (allowance V Y) d v) + Δ*Y := by
  have h1 (v : V) (_ : v ∈ (univ : Finset V)) : d v - allowance V Y ≤ less (allowance V Y) d v :=
    le_max_right _ _
  have he := sum_le_sum h1
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  by_cases hz : Fintype.card V = 0
  · rw [hz,Nat.cast_zero,zero_mul] at he
    have h0 : 0 ≤ Δ*Y := by unfold Δ; positivity
    linarith
  have hle : (Fintype.card V:ℚ)*allowance V Y = Δ*Y := by
    unfold allowance
    field_simp
  rw [hle] at he
  linarith

theorem closed_level (h : g.Settled N (less (allowance V Y) d)) (hf : F ⊆ N)
    (hy : 0 ≤ Y) (hd : ∀ v, 0 ≤ d v ∧ d v ≤ p v) (hpay : (∑ v, p v) = 2*Y) :
    (∑ v, d v) ≤ g.score F p + quoteSlack*Y := by
  have hcap := less_le (allowance_nn V hy) (d:=d) (fun _ => (hd _).1)
  have hh := g.no_quote h hf (fun v => (hcap v).trans (hd v).2)
  have hb := sum_le_sum (s:=(univ : Finset V)) (fun v _ => (hcap v).trans (hd v).2)
  have hl := lost d hy
  unfold quoteSlack
  unfold Δ at hh hl
  linarith only [hh,hb,hl,hpay]

end
end R67.Net
