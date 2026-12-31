import RP.Ticket.Weighted
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] [QCode I]
  {A : Finset I} {F : Fam I} {k d : ℕ}

def misses (z : Selection I) (i : I) : ℚ := if i ∈ z.kept then 0 else 1
def count (l : List (Selection I)) (i : I) : ℚ :=
  (l.map (fun z => misses z i)).sum
def load (d : ℕ) (l : List (Selection I)) (i : I) :=
  max (count l i-(l.length:ℚ)*frac d) 0
def energy (A : Finset I) (d : ℕ) (l : List (Selection I)) :=
  ∑ i ∈ A,load d l i ^ 2

omit [QCode I] in
theorem load_nn (d : ℕ) (l : List (Selection I)) (i : I) : 0 ≤ load d l i :=
  le_max_right _ _

theorem norm_gap (x y : ℚ) (hl : -1 ≤ y) (hu : y ≤ 1) :
    max (x+y) 0 ^ 2 ≤ max x 0 ^ 2 + 2*(max x 0)*y + 1 := by
  have h : y^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have h' : 0 ≤ max x 0 ^ 2 + 2*(max x 0)*y + 1 := by
    nlinarith only [sq_nonneg (max x 0+y),h]
  rcases le_total (x+y) 0 with he|he
  · rw [max_eq_right he];simpa only [zero_pow (by decide : 2 ≠ 0)] using h'
  rw [max_eq_left he]
  have h₁ := show x+y ≤ max x 0+y from add_le_add (le_max_left x 0) le_rfl
  have h₂ := mul_le_mul h₁ h₁ he (he.trans h₁)
  nlinarith only [h₂,h]

omit [QCode I] in
theorem raised (hd : 0<d) (l : List (Selection I)) (i : I) (z : Selection I) :
    load d (z::l) i ^ 2 ≤ load d l i ^ 2 +
      2*(load d l i*(misses z i)-load d l i*frac d)+1 := by
  have hr : 0 ≤ misses z i ∧ misses z i ≤ 1 := by unfold misses;split <;> norm_num
  have ht := norm_gap (count l i-(l.length:ℚ)*frac d) (misses z i-frac d)
    (by linarith only [hr,frac_one hd]) (by linarith only [hr,frac_nn d])
  have he : count (z::l) i-((z::l).length:ℚ)*frac d =
      (count l i-(l.length:ℚ)*frac d)+(misses z i-frac d) := by
    simp only [count,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring
  unfold load
  rw [he,← mul_sub,←mul_assoc]
  exact ht

omit [QCode I] in
theorem filtered (A : Finset I) (f : I → ℚ) (z : Selection I) :
    (∑ i ∈ A,f i * misses z i)=lost A f z.kept := by
  have he : A \ z.kept=A.filter (fun i => i ∉ z.kept) := by ext;simp
  rw [lost,he,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ z.kept <;> simp [misses,h]

theorem grow (hb : bounded F k) (hd : 0<d) (A : Finset I) (l : List (Selection I)) :
    energy A d (weighted A (load d l) k d F::l) ≤ energy A d l + A.card := by
  let z := weighted A (load d l) k d F
  have h : lost A (load d l) z.kept ≤ frac d* ∑ i ∈ A,load d l i :=
    weighted_price (fun i _ => load_nn ..) hd hb
  refine (sum_le_sum (s:=A) fun i _ => raised hd l i z).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one, sum_add_distrib,
    ←mul_sum,sum_sub_distrib,filtered,← sum_mul,mul_comm _ (frac d)]
  unfold energy
  linarith only [h]

end Tickets
