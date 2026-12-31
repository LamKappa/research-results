import RP.SF167.Constants

/-! C21 p3. Parameters use the same grid as the stored certificate. -/
namespace R65.Cfg

def scale : ℕ := 268435456000000
def tol : ℕ := 805306
def r : ℚ := 16563 / 10000
def R : ℚ := 513 / 250
def a : ℚ := 40771 / 62500
def w : ℚ := 264747 / 1000000
def K : ℚ := 54368756243957 / 268435456000000
def Q : ℚ := 60978984538061 / 134217728000000
def active : ℚ := 3 / 40
def b3 : ℚ := 26480990948709 / 67108864000000
def d : ℚ := 10371344926437 / 33554432000000
def doc : ℚ := 2 / 25
def due : ℚ := 19 / 100
def ex : ℚ := 109 / 1000
def o : ℚ := 55130043643909 / 134217728000000
def floorv : ℚ := 1143 / 10000
def φ : ℚ := 1 / 2
def portion : ℚ := 93 / 200
def rate : ℚ := 17 / 125
def t : ℚ := 63853036473301 / 268435456000000
def vmax : ℚ := 13 / 10
def σ : ℚ := 805336 / 268435456000000
def β : ℚ := 1 - Q - o
def b : ℚ := 1 - b3 - 1/100000
def phys : ℚ := 1 / 2
def ε : ℚ := 1 / 10^24
def δ : ℚ := 1 / 10^10
def win : ℕ := 10^13
def μ : ℚ := 940454003 / 1000000000
def h : ℚ := 1 / 100000000
def n : ℕ := 35895308
def m : ℕ := 47137963
def N : ℕ := 62152656
def i : ℕ := 8348674
def ν : ℚ := 1 / 1000000
def p : ℚ := 2000000 / 3569419
def k : ℚ := 1304672 / 3569419
def u : ℚ := 2264747 / 3569419
def ζ : ℚ := p*r*(R*vmax^2+(1+vmax)/2)/10^8
def weight : ℚ := μ*p
def depthMul : ℕ := 19258036455460

theorem p_pos : 0 < p := by norm_num [p]
theorem μ_pos : 0 < μ := by norm_num [μ]
theorem ε_pos : 0 < ε := by norm_num [ε]
theorem ν_pos : 0 < ν := by norm_num [ν]
theorem r_pos : 0 < r := by norm_num [r]
theorem h_pos : 0 < h := by norm_num [h]
theorem h_small : h < 1 := by norm_num [h]
theorem pk : p*a = k := by norm_num [p,a,k]
theorem pu : p*(2+w) = 2*u := by norm_num [p,w,u]
theorem ku : k+u = 1 := by norm_num [k,u]
theorem weight_pos : 0 < weight := mul_pos μ_pos p_pos
theorem err :
    30000*ε + 100*ε/δ + a*δ + 15*win*ε + 3/(win:ℚ) + 120*σ < ν := by
  norm_num [ε,δ,a,win,σ,ν]

end R65.Cfg

namespace R65
/-- Shared charges, measured in prize height. -/
structure Exposure where
  G : ℚ
  X : ℚ
  Ep : ℚ
  Ea : ℚ
  H2 : ℚ
  H3 : ℚ
  nonneg : 0 ≤ G ∧ 0 ≤ X ∧ 0 ≤ Ep ∧ 0 ≤ Ea ∧ 0 ≤ H2 ∧ 0 ≤ H3
namespace Exposure
def D (x : Exposure) : ℚ := x.X + (x.Ep+x.Ea) + x.H2 + x.H3
def S1 (x : Exposure) : ℚ := x.G + x.D
def S2 (x : Exposure) : ℚ := x.S1 - x.X
def H (x : Exposure) (P : ℚ) : ℚ := P - 2*x.S1 + x.X
def tracks (x : Exposure) : ℚ :=
  Cfg.doc*x.X + 2*Cfg.doc*x.Ep + 2*Cfg.rate*x.Ea + 2*Cfg.rate*x.H2 +
    min (3*Cfg.rate) (2*Cfg.due)*x.H3
def award (x : Exposure) : ℚ := Cfg.a*x.G + x.tracks/2
end Exposure
end R65
