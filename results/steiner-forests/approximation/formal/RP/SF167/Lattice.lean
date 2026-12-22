import RP.SF167.Constants

/-! Common denominators and the actual reduced numerator and denominator. -/
namespace R67
open Finset

def OnGrid (d : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x*d=(z:ℚ)

namespace OnGrid
variable {d e f : ℕ} {x y : ℚ}

theorem own (x : ℚ) : OnGrid x.den x := ⟨x.num,Rat.mul_den_eq_num _⟩
theorem zero (d : ℕ) : OnGrid d 0 := ⟨0,by simp⟩
theorem one (d : ℕ) : OnGrid d 1 := ⟨d,by simp⟩
theorem nat (d i : ℕ) : OnGrid d i := ⟨i*d,by simp⟩
theorem int (d : ℕ) (i : ℤ) : OnGrid d i := ⟨i*d,by simp⟩

theorem den (hx : OnGrid d x) (hd : 0 < d) : x.den ∣ d := by
  obtain ⟨z,hz⟩ := hx
  have he : x=Rat.divInt z d := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]
    exact (eq_div_iff (by exact_mod_cast hd.ne' : (d:ℚ)≠0)).mpr hz
  rw [he]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z d)

theorem num (hx : OnGrid d x) (hd : 0 < d) {b : ℕ} (hb : |x| ≤ (b:ℚ)) :
    x.num.natAbs ≤ b*d := by
  have h1 : (x.den:ℚ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd (hx.den hd)
  have h2 := mul_le_mul hb h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 : (x.num.natAbs:ℚ) = |x| * x.den := by
    rw [Nat.cast_natAbs,Int.cast_abs,← Rat.mul_den_eq_num,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg x.den : 0 ≤ (x.den:ℚ))]
  exact_mod_cast h3.trans_le h2

theorem lift (hx : OnGrid d x) (h : d ∣ e) : OnGrid e x := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,rfl⟩ := h
  exact ⟨a*b,by rw [Nat.cast_mul,← mul_assoc,ha];push_cast;rfl⟩

theorem mul (hx : OnGrid d x) (hy : OnGrid e y) : OnGrid (d*e) (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a*b,by rw [Int.cast_mul,Nat.cast_mul,← ha,← hb];ring⟩

theorem mul_nat (hx : OnGrid d x) (n : ℕ) : OnGrid d (x*n) := by
  simpa using hx.mul (nat 1 n)

theorem nat_mul (hx : OnGrid d x) (n : ℕ) : OnGrid d ((n:ℚ)*x) := by
  simpa only [mul_comm] using hx.mul_nat n

theorem sub (hx : OnGrid d x) (hy : OnGrid d y) : OnGrid d (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,by rw [sub_mul,ha,hb,Int.cast_sub]⟩

theorem add (hx : OnGrid d x) (hy : OnGrid d y) : OnGrid d (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [add_mul,ha,hb,Int.cast_add]⟩

theorem neg (hx : OnGrid d x) : OnGrid d (-x) := by simpa using (zero d).sub hx

theorem minimum (hx : OnGrid d x) (hy : OnGrid d y) : OnGrid d (min x y) := by
  rcases le_total x y with h|h
  · exact (min_eq_left h).symm ▸ hx
  exact (min_eq_right h).symm ▸ hy

theorem sum {I : Type} (S : Finset I) {c : I → ℚ} (h : ∀ i ∈ S, OnGrid d (c i)) :
    OnGrid d (∑ i ∈ S,c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact zero d
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem divide (hx : OnGrid d x) (n : ℕ) : OnGrid (d*n) (x/(n:ℚ)) := by
  by_cases he : n=0
  · rw [he,Nat.cast_zero,div_zero];exact zero _
  obtain ⟨a,ha⟩ := hx
  refine ⟨a,?_⟩
  rw [Nat.cast_mul,mul_comm (d:ℚ),← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast he),ha]

theorem by_mod (hx : OnGrid d x) (h : e ∣ f) : OnGrid (d*f) (x/e) :=
  (hx.divide e).lift (Nat.mul_dvd_mul_left _ h)

end OnGrid
end R67
