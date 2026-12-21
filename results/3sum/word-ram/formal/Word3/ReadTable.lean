import Word3.Reorder
import Word3.Stock

/-! The scalar schedule returns every combined entry on the flat block
axis. The axis order has an explicit permutation independent of values. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1600000

namespace Word3.ReadTable
open Scale Dims Orbit Blocks Banks Outer
variable {κ p m a v : ℕ} [Fact p.Prime]
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [AddCommGroup Y] {U : Transform.Kernel Y Z (· + ·)}

abbrev permute (v a : ℕ) : Pos v a ≃ Fin (a*v) :=
  (Equiv.prodComm (Fin v) (Fin a)).trans finProdFinEquiv

abbrev flat (a v : ℕ) := Fin (a*v)

abbrev In1 (p m a v : ℕ) (Y : Type) :=
  Lhs (flat a v → Dims.Head p (25*m)) (flat a v → Leaf p (25*m)) (flat a v → Dims.Band p (25*m)) Y

abbrev In2 (p m a v : ℕ) (X Y : Type) :=
  Rhs (flat a v → Full p (25*m)) X (flat a v → Dims.Band p (25*m)) Y

def eval (t : Stock κ p m a) (V : Map U)
    (x : In1 p m a v Y) (y : In2 p m a v X Y) (F : X → flat a v → Label (25*m))
    (h : flat a v → Dims.Head p (25*m)) (o : flat a v → Dims.Rest p (25*m))
    (q : flat a v → Label (25*m)) (w : Y) : ℤ :=
  let e := permute v a
  Dense.get t.data t.digit (Wiring.N (25*m)) V
    (Reorder.first e x) (Reorder.second e y) (fun i => Reorder.change e (F i))
    (Reorder.change e h) (Reorder.change e o) (Reorder.change e q) w

theorem eval_eq (t : Stock κ p m a) (V : Map U)
    (x : In1 p m a v Y) (y : In2 p m a v X Y) (F : X → flat a v → Label (25*m))
    (h : flat a v → Dims.Head p (25*m)) (o : flat a v → Dims.Rest p (25*m))
    (q : flat a v → Label (25*m)) (w : Y) :
    eval t V x y F h o q w = Offers.batch (Post.active t.serial) x y F h o q w := by
  unfold eval
  rw [Wiring.merged_table _ _ t.conforms]
  let rel : Offers.Relation (Dims.Head p (25*m)) (Dims.Rest p (25*m))
      (Leaf p (25*m)) (Full p (25*m)) (Label (25*m)) (Dims.Band p (25*m)) :=
    fun h o s a u d => feeds t.serial h o a u s d
  exact Reorder.same (permute v a) rel x y F h o q w

end Word3.ReadTable
