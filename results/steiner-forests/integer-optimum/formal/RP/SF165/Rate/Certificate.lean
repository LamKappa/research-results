import RP.SF165.Rate.P3
import RP.SF165.Rate.ResponseBounds
import RP.SF165.Rate.Early
import RP.SF165.Rate.SpanValues
import RP.SF165.Rate.Larger
import RP.SF165.Rate.Permission
import RP.SF165.Rate.BlendValue
import RP.SF165.Rate.Config
import RP.SF165.Rate.Runtime

/-! Complete p3 price and posterior certificate. The public actions use the
actual price, the exposure ratio and two observable flags. The posterior is
used only in the existence witness, through the separate function 'prob'.
These theorems concern local payment obligations, not the geometric or
algorithmic realization of the physical orders. -/
namespace R65.Rate
open Cfg

theorem closed_domains (k : Kind) (s f : ℚ) (h : Valid k s f) (miss : Bool)
    (p q : ℚ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    Response k s f miss p q ((p3.profile h miss).act) :=
  p3.response_on h miss hp hpq hq

theorem certificate (pr miss : Bool) (s f : ℚ)
    (hs : 0 ≤ s) (hs' : s ≤ R) (hf : 0 ≤ f) (hf' : f ≤ 1) (hn : pr = false → f = 1)
    (p q : ℚ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    Response (classify pr s) s f miss p q (p3.action pr s f miss) :=
  p3.response (classify_ok hs hs' hf hf' hn).1 miss hp hpq hq

open Tempo Tempo.Joint QCode

theorem computation {I : Type} {m : I → Scale} {x : I → Word}
    {pr miss : I → Bool} {s f p q : I → ℚ}
    (hp : Joint.Ready m x pr) (hs : Joint.Ready m x s) (hf : Joint.Ready m x f)
    (hn : Joint.Ready m x miss) (ha : Joint.Ready m x p) (hb : Joint.Ready m x q)
    (j : Index) : RateReady m x p3 pr s f miss p q j :=
  Joint.Ready.rate p3 hp hs hf hn ha hb j

end R65.Rate
