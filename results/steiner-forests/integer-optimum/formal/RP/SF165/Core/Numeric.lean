import RP.SF165.Core.Powers
import RP.SF165.Core.Schedule

namespace R65.Clock
open Cfg
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- The twelve rational comparisons needed by (16) and (17), including
the nonnegative coefficient multiplying (6). -/
theorem check : Numeric := by
  have u' := ((Bound.exact 1).sub
    ((Bound.exact (1+Cfg.i*Cfg.h)).mul bound_i (by decide +kernel))).div
      ((Bound.exact 1).sub ((Bound.exact (1-Cfg.h)).mul bound_i
        (by decide +kernel))) (by decide +kernel)
  have y2 := bound_n.sq (by decide +kernel)
  have b2 := bound_m.sq (by decide +kernel)
  have z2 := bound_N.sq (by decide +kernel)
  have t := (y2.sub b2).div (.exact (2-Cfg.h)) (by decide +kernel)
  have tail := (b2.sub z2).div (.exact (2-Cfg.h)) (by decide +kernel)
  have a₀ := (Bound.exact (Cfg.n*Cfg.h-1)).add bound_n
  have wk := bound_n.sub bound_m
  have f := wk.sub (t.div bound_i (by decide +kernel))
  have x := bound_n.sub bound_N
  have v := (x.sub (t.div bound_i (by decide +kernel))).sub tail
  have e := v.add ((u'.mul t (by decide +kernel)).div bound_i (by decide +kernel))
  have k₁ := (Bound.exact 1).sub bound_N
  have d := (Bound.exact 2).mul e (by decide +kernel)
  have tax := x.sub d
  have over := ((Bound.exact ((Cfg.N-Cfg.m : ℕ)*Cfg.h)).mul bound_N
    (by decide +kernel)).div (.exact (1-Cfg.h)) (by decide +kernel)
  have cut := (bound_N.mul (bound_m.sub bound_N)
    (by decide +kernel)).div (.exact (1-Cfg.h)) (by decide +kernel)
  exact
    { lo := f.le a₀ (by decide +kernel)
      sign := (Bound.exact 0).le a₀ (by decide +kernel)
      mid := a₀.le v (by decide +kernel)
      hi := a₀.le wk (by decide +kernel)
      y := (bound_N.add e).le (.exact (μ*u)) (by decide +kernel)
      g := (k₁.sub d).le (.exact (μ*k)) (by decide +kernel)
      x := ((x.sub e).sub over).le (.exact (μ*p*doc/2)) (by decide +kernel)
      paid := tax.le (.exact (μ*p*(2*doc)/2)) (by decide +kernel)
      other := (tax.add (a₀.div (.exact 2) (by decide +kernel))).le
        (.exact (μ*p*(2*rate)/2)) (by decide +kernel)
      two := ((tax.add a₀).sub cut).le (.exact (μ*p*(2*rate)/2)) (by decide +kernel)
      many := (tax.add a₀).le (.exact (μ*p*(min (3*rate) (2*due))/2)) (by decide +kernel)
      total := (((k₁.add (.exact err)).add (.exact (2*μ*u))).add
        (.exact (μ*(ν+ζ)))).le (.exact (r-ν)) (by decide +kernel) }

end R65.Clock
