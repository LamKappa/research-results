import RP.SF165.Rate.Check

/-! Separation of the two affine arguments in each monetary inequality.
An opposing plan is already accounted for in the board. In particular the
weight multiplying the pure crossing fraction is C-rv, independent of s. -/
namespace R65.Rate
open Cfg
variable {m : W3}

theorem avg_earlyBase_left (hm : m.Good) (g : Signal) (B : Three Board) (A : Body) (c : Col) :
    m.avg (fun i => earlyBase g (B i) A c) = earlyBase g (Board.avg m B) A c := by
  cases c <;> simp only [earlyBase,Board.avg,Point.avg,W3.avg_add,W3.avg_sub,W3.avg_mul',
    W3.avg_const hm]

theorem avg_earlyBase_right (hm : m.Good) (g : Signal) (B : Board) (A : Three Body) (c : Col) :
    m.avg (fun i => earlyBase g B (A i) c) = earlyBase g B (Body.avg m A) c := by
  cases c <;> simp only [earlyBase,Body.avg,W3.avg_add,W3.avg_sub,W3.avg_mul,
    W3.avg_const hm]

theorem avg_flex_left (hm : m.Good) (g : Signal) (B : Three Board) (A : Body) (b : Branch) (c : Col) :
    m.avg (fun i => earlyFlex g (B i) A b c) = earlyFlex g (Board.avg m B) A b c := by
  cases c <;> simp only [earlyFlex,avg_earlyBase_left hm,flexibleOffer,earlyG,earlyA,earlyU,
    Board.avg,Point.avg,W3.avg_add,W3.avg_sub,W3.avg_mul,W3.avg_neg,W3.avg_ite,W3.avg_const hm]

theorem avg_flex_right (hm : m.Good) (g : Signal) (B : Board) (A : Three Body) (b : Branch) (c : Col) :
    m.avg (fun i => earlyFlex g B (A i) b c) = earlyFlex g B (Body.avg m A) b c := by
  simp only [earlyFlex,avg_earlyBase_right hm,Body.avg,Lengths.avg,
    W3.avg_add,W3.avg_sub,W3.avg_mul',W3.avg_const hm]

theorem avg_cut (hm : m.Good) (f : Three ℚ) (j : Cut) :
    m.avg (fun i => j.atF (f i)) = j.atF (m.avg f) := by
  cases j <;> simp only [Cut.atF,W3.avg_div,W3.avg_add,W3.avg_const hm]

set_option maxHeartbeats 1000000 in
theorem avg_margin_left (hm : m.Good) (k : Kind) (g : Signal)
    (B : Three Board) (A : Body) (b : Bill) :
    m.avg (fun i => margin k g (B i) A b) = margin k g (Board.avg m B) A b := by
  cases b with
  | early br c => exact avg_flex_left hm g B A br c
  | ordinary c =>
    cases c <;> simp only [margin,avg_earlyBase_left hm,ordinaryOffer,Board.avg,
      W3.avg_add,W3.avg_mul,W3.avg_const hm]
  | _ =>
    simp only [margin,share,S,H,priceSmall,priceWide,priceThree,Board.avg,Point.avg,
      W3.avg_add,W3.avg_sub,W3.avg_mul,W3.avg_mul',W3.avg_ite,W3.avg_const hm,avg_cut hm]

set_option maxHeartbeats 1000000 in
theorem avg_margin_right (hm : m.Good) (k : Kind) (g : Signal)
    (B : Board) (A : Three Body) (b : Bill) :
    m.avg (fun i => margin k g B (A i) b) = margin k g B (Body.avg m A) b := by
  cases b with
  | early br c => exact avg_flex_right hm g B A br c
  | _ =>
    simp only [margin,share,S,H,priceSmall,priceWide,priceThree,Body.avg,Plan.avg,
      W3.avg_add,W3.avg_sub,W3.avg_mul,W3.avg_div,W3.avg_ite,W3.avg_const hm,avg_earlyBase_right hm]

theorem margin_polar (hm : m.Good) {k : Kind} {g : Signal} {miss : Bool}
    {B : Three Board} {A : Three Body}
    (hc : ∀ ij ∈ checks, Polar k miss g (B ij.1) (B ij.2) (A ij.1) (A ij.2))
    {b : Bill} (hb : b ∈ bills k miss g) :
    -σ ≤ margin k g (Board.avg m B) (Body.avg m A) b := by
  have ht := W3.polar hm (h := fun i j => margin k g (B i) (A j) b)
    (x := -σ) (fun ij hij => hc ij hij b hb)
  simpa only [avg_margin_right hm,avg_margin_left hm] using ht

end R65.Rate
