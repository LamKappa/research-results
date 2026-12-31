import RP.SF165.Core.Params

namespace R65.Clock
open Finset
def z (j : ℕ) : ℚ := (1-Cfg.h)^j
def U (j : ℕ) : ℚ := (1-(1+j*Cfg.h)*z j)/(1-(1-Cfg.h)*z j)

/-- The time rule in section 10. The LAST branch retains the discount
with coefficient z (N-j-1), and does not restore that fraction. -/
def quote (P T : ℚ) (x : Exposure) (L D₁ D₂ Δ : ℚ) (j : ℕ) : ℚ :=
  if j < Cfg.n then
    z j * (T+x.G) + (1-z j)*(D₁+L)
  else if j < Cfg.m then
    z j * (T+x.S1-L) + z j * ((1-z j/z Cfg.i+z j/z Cfg.i*U Cfg.i)*x.H P -
      (1-z j/z Cfg.i)*(D₂-Δ))
  else
    z j * (T+x.S1) + (1-z j)*z j*(x.H P-D₂) -
      z (Cfg.N-j-1)*(z j*x.X + (z j)^2*x.H2)

/-- A support for the stopping side. P is the total prize, equal to 2Y. -/
def Evidence (P T Z : ℚ) (x : Exposure) : Prop :=
  ∃ L D₁ D₂ Δ : ℚ,
    0 ≤ L ∧ 0 ≤ D₂ ∧ 0 ≤ Δ ∧
    D₁ ≤ D₂-Δ + x.Ea/2 + x.H2 + x.H3 ∧
    Z ≤ z Cfg.N * P + 20 * (Cfg.N:ℚ) * Cfg.h^2 * T +
      ∑ j ∈ range Cfg.N, Cfg.h * quote P T x L D₁ D₂ Δ j

theorem z_pos (j : ℕ) : 0 < z j := pow_pos (sub_pos.mpr Cfg.h_small) j
theorem z_start : z 0 = 1 := pow_zero _
theorem z_succ (j : ℕ) : z (j+1)= z j*(1-Cfg.h) := pow_succ .. 
theorem z_add (j k : ℕ) : z (j+k) = z j * z k := pow_add .. 
theorem z_le (j : ℕ) : z j ≤ 1 := by
  exact pow_le_one₀ (sub_pos.mpr Cfg.h_small).le (sub_le_self _ Cfg.h_pos.le)
end R65.Clock
