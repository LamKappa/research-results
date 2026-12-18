import RP.Receipt.Mixed
namespace Rates
theorem joinPrice (w : Window) (s : ℚ) {l r : Tree} (hl : l.verify (w.left s))
    (hr : r.verify (w.right s)) :
    (Tree.price s l r).verify w := by
  change (l.verify (w.left s) && r.verify (w.right s)) = true
  rw [hl,hr]; rfl

theorem joinBand (w : Window) (x : ℚ) {l r : Tree} (hl : l.verify (w.bot x))
    (hr : r.verify (w.top x)) :
    (Tree.level x l r).verify w := by
  change (l.verify (w.bot x) && r.verify (w.top x)) = true
  rw [hl,hr]; rfl

end Rates
namespace Rates

inductive Valid : Tree → Window → Prop where
  | checked (w : Window) {t : Tree} : t.verify w → Valid t w
  | price (w : Window) (s : ℚ) {l r : Tree} :
    Valid l (w.left s) → Valid r (w.right s) → Valid (.price s l r) w
  | level (w : Window) (x : ℚ) {l r : Tree} :
    Valid l (w.bot x) → Valid r (w.top x) → Valid (.level x l r) w

theorem Valid.sound {w : Window} {t : Tree} (hv : Valid t w) : t.verify w := by
  induction hv with
  | checked _ ht => exact ht
  | price w s _ _ hl hr => exact joinPrice w s hl hr
  | level w x _ _ hl hr => exact joinBand w x hl hr

end Rates
