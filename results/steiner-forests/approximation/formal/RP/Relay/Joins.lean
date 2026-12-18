import RP.Relay.Tree
namespace Relay
theorem joinPrice (w : Box) (s : ℚ) {l r : Tree} (hl : l.verify (w.left s))
    (hr : r.verify (w.right s)) :
    (Tree.price s l r).verify w := by
  change (l.verify (w.left s) && r.verify (w.right s)) = true
  rw [hl,hr]; rfl

theorem joinBand (w : Box) (x : ℚ) {l r : Tree} (hl : l.verify (w.bot x))
    (hr : r.verify (w.top x)) :
    (Tree.level x l r).verify w := by
  change (l.verify (w.bot x) && r.verify (w.top x)) = true
  rw [hl,hr]; rfl

end Relay

