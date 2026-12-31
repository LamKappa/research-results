import RP.Tempo.Supply
import Mathlib.Algebra.Order.Archimedean.Basic
namespace Tempo.Matrix.Input
open QCode Tickets Finset

theorem same_entries {n d : ℕ} (r t : Fin n → R67.Mask (Fin d))
    (h : (Input.mk n d r).supply=(Input.mk n d t).supply) : r=t := by
  have he : columns univ r = columns univ t := congrArg Prod.snd (QCode.sep h)
  funext i j
  have hc : col univ r j=col univ t j := by rw [← exact_col,he,exact_col]
  have h0 : r i j ≠ 0 ↔ t i j ≠ 0 := by
    have : i ∈ col univ r j ↔ i ∈ col univ t j := by rw [hc]
    simpa [col] using this
  rcases R67.bit_cases (r i j) with ha|ha <;>
    rcases R67.bit_cases (t i j) with hb|hb <;> simp_all

theorem error_choice (δ : ℚ) (hd : 0<δ) :
    ∃ d : ℕ, 0<d ∧ (1:ℚ)/d ≤ δ := by
  obtain ⟨d,h⟩ := exists_nat_gt (1/δ)
  have hp : (0:ℚ)<d := lt_trans (by positivity) h
  have hn : 0<d := by exact_mod_cast hp
  refine ⟨d,hn,(div_le_iff₀ hp).mpr ?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ hd).mp h).le

theorem for_rational_error (m : Scale) (k : ℕ) {δ : ℚ} (hd : 0<δ) :
    ∃ d : ℕ, ∃ p : Program, ∃ e : ℕ, 0<d ∧ (1:ℚ)/d ≤ δ ∧
      ∀ a : Input, a.Promised k →
       let run := p.run m a.supply
       run.2 ≤ (a.n+a.d+2)^e ∧
       ∃ L : List (Page (Fin a.n) (Fin a.d)),run.1=word L ∧
         L=result k d a ∧ a.Valid k d L ∧
         ∀ i,lost L i ≤ δ*L.length := by
  obtain ⟨d,h1,h2⟩ := error_choice δ hd
  obtain ⟨p,e,he⟩ := uniform m k d h1
  refine ⟨d,p,e,h1,h2,?_⟩
  intro a ha
  obtain ⟨hc,L,hp,hr,hv⟩ := he a ha
  refine ⟨hc,L,hp,hr,hv,?_⟩
  intro i
  apply (hv.2.1 i).trans
  rw [div_eq_mul_one_div,mul_comm δ]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
end Tempo.Matrix.Input
