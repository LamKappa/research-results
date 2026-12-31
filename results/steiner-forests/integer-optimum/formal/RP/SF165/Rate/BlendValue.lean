import RP.SF165.Rate.Plans

/-! The sparse table is read with the given integer weights. The quotient of
the weighted sum agrees with the convex blend on all fourteen coordinates. -/
namespace R65.Rate
open Cfg

def Observable (g : Plan → ℚ) :=
  ∀ (m : W3) (P : Three Plan), g (Plan.avg m P) = m.avg (fun i => g (P i))

def totalValue (k : Role) (g : Plan → ℚ) : Mix → ℚ
  | [] => 0
  | (i,n)::ls => n*g (pick k i) + totalValue k g ls

theorem ratio_mul (n r : ℕ) : ((n+r:ℕ):ℚ) * ratio n r = n := by
  by_cases h : n+r=0
  · have hn : n=0 := by omega
    simp [hn,ratio]
  have h₁ : ((n+r:ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
  exact mul_div_cancel₀ _ h₁

theorem blend_value (k : Role) {g : Plan → ℚ} (h : Observable g) (ls : Mix) :
    (mass ls:ℚ)*g (blend k ls) = totalValue k g ls := by
  induction ls with
  | nil => simp only [mass,Nat.cast_zero,zero_mul,totalValue]
  | cons q l ih =>
    obtain ⟨i,n⟩ := q
    rw [mass,blend,totalValue,h _ _]
    simp only [W3.avg,mixW,tri_zero,tri_one,tri_two,zero_mul,add_zero]
    have hr := ratio_mul n (mass l)
    rw [mul_add,← mul_assoc,hr,← mul_assoc,mul_sub,mul_one,hr,Nat.cast_add]
    linarith only [ih]

theorem BlendValue {k : Role} {g : Plan → ℚ} {ls : Mix}
    (h : Observable g) (ok : ls.ok k) :
    g (blend k ls) = totalValue k g ls / scale := by
  have hp : (scale:ℚ) ≠ 0 := by decide +kernel
  have he := blend_value k h ls
  rw [ok.2.1,mul_comm] at he
  exact (eq_div_iff hp).mpr he

def projection : Fin 14 → Plan → ℚ
  | 0 => Plan.c
  | 1 => Plan.x
  | 2 => Plan.y
  | 3 => Plan.z
  | 4 => Plan.L
  | 5 => Plan.D
  | 6 => Plan.J
  | 7 => Plan.lam
  | 8 => Plan.U
  | 9 => Plan.ell
  | 10 => Plan.rho
  | 11 => Plan.g1
  | 12 => Plan.g2
  | _ => Plan.far

theorem projection_ok (j : Fin 14) : Observable (projection j) := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨
      j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro w P <;> rfl

theorem exact_mixture {k : Role} {ls : Mix} (ok : ls.ok k) (j : Fin 14) :
    projection j (blend k ls) = totalValue k (projection j) ls / scale :=
  BlendValue (projection_ok j) ok

end R65.Rate
