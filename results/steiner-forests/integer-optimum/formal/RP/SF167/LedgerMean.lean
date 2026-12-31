import RP.SF167.Dive
namespace R67
noncomputable section
open Finset
variable {I J : Type} {l : List I} {a b : I → ℚ} {c : ℚ}

def average (l : List I) (f : I → ℚ) :=
  (∑ i : Fin l.length,f (l.get i))/l.length

theorem average_mono (h : ∀ i ∈ l,a i ≤ b i) :
    average l a ≤ average l b :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h _ (l.get_mem i))
    (Nat.cast_nonneg _)

theorem average_low (hl : 0<l.length) (h : ∀ i ∈ l,c ≤ a i) :
    c ≤ average l a := by
  rw [average,le_div_iff₀ (by positivity)]
  have hh := sum_le_sum (s:=univ) (fun i _ => h _ (l.get_mem i))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using hh

theorem average_high (hl : 0<l.length) (h : ∀ i ∈ l,a i ≤ c) :
    average l a ≤ c := by
  rw [average,div_le_iff₀ (by positivity)]
  have hh := sum_le_sum (s:=univ) (fun i _ => h _ (l.get_mem i))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using hh

theorem average_flat (hl : 0<l.length) (c : ℚ) :
    average l (fun _ => c)=c :=
  le_antisymm (average_high hl (fun _ _ => le_rfl)) (average_low hl (fun _ _ => le_rfl))

theorem average_on (l : List I) (a : I → ℚ) :
    average l a=(l.map a).sum/l.length := by
  rw [average,Net.sum_get]
theorem average_mul (l : List I) (c : ℚ) (a : I → ℚ) :
    c*average l a=average l (fun i => c*a i) := by
  simp only [average,← mul_sum,← mul_div_assoc]
theorem average_plus (l : List I) (a b : I → ℚ) :
    average l (fun i => a i+b i)=average l a+average l b := by
  simp only [average,sum_add_distrib,add_div]
theorem average_sum (l : List I) (S : Finset J) (f : I → J → ℚ) :
    (∑ j ∈ S,average l (fun i => f i j)) = average l (fun i => ∑ j ∈ S,f i j) := by
  simp only [average,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem average_bill (l : List I) (S : Finset J) (c : J → ℚ) (f : I → J → ℚ) :
    (∑ j ∈ S,c j*average l (fun i => f i j)) =
    average l (fun i => ∑ j ∈ S,c j*f i j) := by
  simp_rw [average_mul]
  exact average_sum l S (fun i j => c j*f i j)
end
end R67
