import RP.Relay.Cells.Roots
import RP.Relay.ReadTree

namespace Relay
open Cells

theorem hasPlain : plainTree.loaded := by decide +kernel
theorem hasHigh : highTree.loaded := by decide +kernel

/-- The table response. Exact rational inputs. The last argument is the
external amount prior to capping; the tester uses the same cap. -/
def respond (s x e : ℚ) : Method × Reply :=
  if 1 < x then highTree.lookup s x (min J e)
  else (.basic,(plainTree.lookup s x (min J e)).2)

theorem all_prices {s x e : ℚ} (hs : 0 ≤ s) (hs' : s ≤ J) (hx : 0 < x)
    (hx' : x ≤ 2) (he : 0 ≤ e) (he' : e ≤ p*expiry x) :
    answers s x (min J e) (respond s x e).1 (respond s x e).2 := by
  have h0 := le_min Jpos.le he
  have h1 := min_le_left J e
  have h2 := (min_le_right J e).trans he'
  unfold respond
  split
  · next h =>
    exact Tree.found highValid.sound hasHigh (s:=s) (x:=x)
      ⟨hs,hs',h.le,hx'⟩ (by simp [high,h]) h0 h1 h2
  · next h =>
    exact Tree.found plainValid.sound hasPlain (s:=s) (x:=x)
      ⟨hs,hs',hx.le,le_of_not_gt h⟩ (by simp [plain,h]) h0 h1 h2

end Relay

