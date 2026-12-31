import RP.SF165.Ledger.Fractions
import RP.SF165.Ledger.Trader

namespace R65.Ledger
noncomputable section
open Rate

def invoice (k : Kind) (s f q : ℚ) (secure : Bool) (P : Plan) :=
  if k == .capOrd then ordinaryCapDue q (decide (q=1)) P else
    regularDue s f q (decide (q=1)) secure P

theorem base_transfer {s f q y n l μ : ℚ} {k : Kind} {secure : Bool} {P : Plan}
    {z : Body} (hy : 0 ≤ y) (hn : q*y=n) (hl : (1-q)*y=l)
    (hq : pureCost k s f s q (decide (q=1)) secure P ≤
      (1-q)*Rate.S s z + q*Rate.H s z + Cfg.σ)
    (hr : μ ≤ max (f*P.half) (s*P.z+invoice k s f q secure P)) :
    μ*y ≤ (Rate.S s z*l + Rate.H s z*n + P.x*(y+n) - (P.x+P.y)*(s*y)) +
      Cfg.σ*y + P.z*(s*y) + P.rest*((1+Rate.hinge f q)*y/2) +
      (P.U+P.ell)*(y+n)/2 := by
  have hx : Rate.core s f q P+μ ≤ (1-q)*Rate.S s z + q*Rate.H s z + Cfg.σ :=
    le_trans (add_le_add le_rfl hr) hq
  have hh := mul_le_mul_of_nonneg_right hx hy
  unfold Rate.core at hh
  rw [←hn,←hl]
  ring_nf at hh ⊢
  linarith only [hh]

end
end R65.Ledger
