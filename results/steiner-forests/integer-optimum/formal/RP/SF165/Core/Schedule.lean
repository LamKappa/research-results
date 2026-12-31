import RP.SF165.Core.ClockDef
namespace R65.Clock
open Cfg
/-! Aggregated coefficients. These definitions contain the exact powers. -/
def ran := z Cfg.n - z Cfg.N
def k' := 1-z Cfg.N
def e₀ := Cfg.n*Cfg.h-1+z Cfg.n
def S := ((z Cfg.n)^2-(z Cfg.m)^2)/(2-Cfg.h)
def R₁ := ((z Cfg.m)^2-(z Cfg.N)^2)/(2-Cfg.h)
def F₀ := z Cfg.n - z Cfg.m - S/z Cfg.i
def ev := ran-S/z Cfg.i-R₁
def eta := ev + U Cfg.i * S/z Cfg.i
def bx := ran-eta-(Cfg.N-Cfg.m : ℕ)*Cfg.h*z Cfg.N/(1-Cfg.h)
def bp := ran-2*eta
def ba := bp+e₀/2
def b₂ := bp+e₀-z Cfg.N*(z Cfg.m-z Cfg.N)/(1-Cfg.h)
def b₃ := bp+e₀
def err := 20*(Cfg.N:ℚ)*Cfg.h^2
def aggregate (P T : ℚ) (x : Exposure) : ℚ :=
  (z Cfg.N+eta)*P + (k'+err)*T + (k'-2*eta)*x.G +
  bx*x.X + bp*x.Ep + ba*x.Ea + b₂*x.H2 + b₃*x.H3

structure Numeric : Prop where
  lo : F₀ ≤ e₀
  sign : 0 ≤ e₀
  mid : e₀ ≤ ev
  hi : e₀ ≤ z Cfg.n - z Cfg.m
  y : z Cfg.N+eta ≤ μ*u
  g : k'-2*eta ≤ μ*k
  x : bx ≤ μ*p*doc/2
  paid : bp ≤ μ*p*(2*doc)/2
  other : ba ≤ μ*p*(2*rate)/2
  two : b₂ ≤ μ*p*(2*rate)/2
  many : b₃ ≤ μ*p*(min (3*rate) (2*due))/2
  total : k'+err+2*μ*u+μ*(ν+ζ) ≤ r-ν
end R65.Clock
