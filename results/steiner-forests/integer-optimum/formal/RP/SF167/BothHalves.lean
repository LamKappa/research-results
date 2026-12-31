import RP.SF167.SplitRows
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

open Price (K)
variable {A : Finset (Finset V)} {p₀ : Finset V → ℚ} {c u₀ : ℚ}

def SingleIncome (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (J : Finset V) (p₀ : Finset V → ℚ) (c u₀ : ℚ) :=
  (-Price.a/2 ≤ c) ∧ 0≤u₀ ∧ 10*u₀ ≤ Price.a+c ∧ 8*u₀ ≤ Price.a+2*c ∧
  (∀ U ∈ traffic g P F r J, Price.a/4+c/2 ≤ p₀ U) ∧
  (∀ U ∈ goodSites g P F T r J, (Price.a+c)/2-u₀ ≤ p₀ U) ∧
  (∀ U ∈ traffic g P F r J, word g U=finalMask g P F T J → Price.a+c ≤ p₀ U) ∧
  (count g P F r J ≤ 4 → ∀ U ∈ goodSites g P F T r J,∀ W ∈ goodSites g P F T r J,
      U≠W → word g U+word g W=finalMask g P F T J → Price.a+c ≤ p₀ U+p₀ W)

variable (h₀ : SingleIncome g P F T r J p₀ c u₀)
    (hp : LastSeat g P F T J)
include h₀ hp

theorem one_side (ha : A ⊆ goodSites g P F T r J)
    (hx : (∑ U ∈ A,word g U)=finalMask g P F T J) :
    Price.a+c-(if count g P F r J≤4 then 0 else 2*u₀) ≤ ∑ U ∈ A,p₀ U := by
  obtain ⟨hlo,hn,hsmall,_,_,hgood,hlast,hfour⟩ := h₀
  have ht : 0 ≤ (if count g P F r J ≤4 then 0 else 2*u₀) := by split <;> linarith
  have hu : 0 < A.card := by
    rw [card_pos]
    by_contra hh
    obtain ⟨d,hd⟩ := last_named hp
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at hx
    exact hd (congrFun hx.symm d)
  by_cases hv : A.card=1
  · obtain ⟨U,rfl⟩ := card_eq_one.mp hv
    rw [sum_singleton] at hx ⊢
    exact (sub_le_self _ ht).trans (hlast U (mem_filter.mp (ha (mem_singleton_self _))).1 hx)
  have hl := sum_le_sum (s:=A) fun U hh => hgood U (ha hh)
  rw [sum_const,nsmul_eq_mul] at hl
  by_cases h₂ : A.card=2
  · split
    next h₄ =>
      rw [sub_zero]
      obtain ⟨U,W,hne,hA⟩ := card_eq_two.mp h₂
      rw [hA,sum_pair hne] at hx ⊢
      rw [hA] at ha
      exact hfour h₄ _ (ha (mem_insert_self ..)) _
        (ha (mem_insert_of_mem (mem_singleton_self _))) hne hx
    rw [h₂,Nat.cast_ofNat] at hl
    linarith only [hl]
  have h₁ : (3:ℚ) ≤ A.card := by exact_mod_cast (show 3 ≤ A.card by omega)
  have h₃ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (Price.a+c)/2-u₀ by linarith only [hn,hsmall])
  linarith only [h₃,hsmall,hn,hl,ht]

end
end R67.Era
