import DD.Weave.Clip
import DD.Weave.Distance
/-! Payment (26) at an actual rather than a nominal stem. When the
parent stem exceeds the fork distance the first correction vanishes,
so a single third-contact loss suffices. -/
namespace DD.Weave
open Price
noncomputable section

theorem before_savings {x z w a b p p' Y y d : ℝ}
    (x0 : 0 ≤ x) (a0 : 0 ≤ a) (ap : a ≤ p) (pb : p ≤ b) (pp : p ≤ p')
    (wx : z = min w x) (w0 : 0 ≤ w)
    (close : z = w → p' = p) (m : Y ≤ x)
    (dn : 0 ≤ d) (dy : Y ≤ y+d) :
    min (savings a z Y) (savings b z Y) ≤ savings p' w y + d := by
  rcases le_total w x with k|k
  · have q : z = w := wx.trans (min_eq_left k)
    rw [close q,q]
    refine (end_gain ap pb w Y).trans ?_
    unfold savings
    linarith only [cost_loss w p dn dy]
  · have q : z = x := wx.trans (min_eq_right k)
    rw [q]
    have g := extra_nn (a0.trans (ap.trans pp)) w0 y
    rw [(far_stem a0 m x0).2]
    exact (min_le_left ..).trans (add_nonneg g dn)

theorem access_drop {a p z w y Y d : ℝ} (az : a ≤ p)
    (wz : z ≤ w) (dn : 0 ≤ d) (dy : Y ≤ y+d) :
    reachCost a z Y ≤ reachCost p w y + d + (w-z) := by
  have v := (cost_increasing z Y az).trans (cost_loss z p dn dy)
  have l : reachCost p z y ≤ reachCost p w y + (w-z) := by
    rw [reachCost,reachCost,←min_add_add_right,←max_add_add_right]
    exact min_le_min (by linarith) (max_le_max (by linarith) (by linarith))
  linarith only [v,l]

theorem prebill {x z w a b p p' Y y d W : ℝ}
    (x0 : 0 ≤ x) (a0 : 0 ≤ a) (ap : a ≤ p) (pb : p ≤ b) (pp : p ≤ p')
    (wx : z = min w x) (w0 : 0 ≤ w)
    (close : z = w → p' = p) (m : Y ≤ x)
    (dn : 0 ≤ d) (dy : Y ≤ y+d) :
    e*min (savings a z Y) (savings b z Y) + e₃*max 0 (reachCost a z Y-W) ≤
      e*savings p' w y + e₃*max 0 (reachCost p' w y-(W+d)) +
        (e+2*e₃)*d + e₃*(w-z) := by
  have h := before_savings x0 a0 ap pb pp wx w0 close m dn dy
  have wz : z ≤ w := wx.trans_le (min_le_left ..)
  have g := access_drop (ap.trans pp) wz dn dy
  have u : max 0 (reachCost a z Y-W) ≤ max 0 (reachCost p' w y-(W+d)) + (2*d+(w-z)) := by
    rw [←max_add_add_right];exact max_le_max (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h e_pos.le,mul_le_mul_of_nonneg_left u e₃_pos.le]
end
end DD.Weave
