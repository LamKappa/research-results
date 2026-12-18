import RP.Relay.Joins
namespace Relay

inductive Valid : Tree → Box → Prop where
  | checked (w : Box) {t : Tree} : t.verify w → Valid t w
  | price (w : Box) (s : ℚ) {l r : Tree} :
    Valid l (w.left s) → Valid r (w.right s) → Valid (.price s l r) w
  | level (w : Box) (x : ℚ) {l r : Tree} :
    Valid l (w.bot x) → Valid r (w.top x) → Valid (.level x l r) w

theorem Valid.sound {w : Box} {t : Tree} (hv : Valid t w) : t.verify w := by
  induction hv with
  | checked _ ht => exact ht
  | price w s _ _ hl hr => exact joinPrice w s hl hr
  | level w x _ _ hl hr => exact joinBand w x hl hr

end Relay

