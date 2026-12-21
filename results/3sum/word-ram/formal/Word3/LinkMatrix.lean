import Word3.LinkWriter
import Word3.ColumnOrder
import Word3.RankEvaluators

/-! The physical target row is the first original occurrence. The
column is the least-significant-coordinate-first number of the whole
high label, with the direct and block coordinates restored. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task

abbrev Address (x : Task p m W) :=
  Point ℤ p (directRows p m x.a) (Fin x.a) (HeaderSpace p (25*m)) (SourceEnd p (25*m))

def offset (x : Task p m W) (q : x.Address) :=
  primaryIndex x.J.x.C q.1 * p^x.h +
    (Numbering.labels p x.h ((highMap p m x.a).symm q.2)).val

def volume (x : Task p m W) := Columns.cellCount p x.h x.J.x.c

theorem primary_ok {l : ℕ} {v : Fin l → ℤ} {a : ℤ} (ha : a ∈ Grouped.keys v) :
    ∃ i : Fin l, v i=a ∧ primaryIndex v a=i.val :=
  index_exists (Collision.unique_mem.mpr ha)

theorem primary_lt {l : ℕ} {v : Fin l → ℤ} {a : ℤ} (ha : a ∈ Grouped.keys v) :
    primaryIndex v a < l := by
  obtain ⟨i,_,hi⟩ := primary_ok ha
  rw [hi]
  exact i.isLt

theorem primary_inj {l : ℕ} {v : Fin l → ℤ} {a b : ℤ} (ha : a ∈ Grouped.keys v)
    (hb : b ∈ Grouped.keys v) (he : primaryIndex v a=primaryIndex v b) : a=b := by
  obtain ⟨i,h1,h2⟩ := primary_ok ha
  obtain ⟨j,h3,h4⟩ := primary_ok hb
  exact h1.symm.trans ((congrArg v (Fin.ext (h2.symm.trans (he.trans h4)))).trans h3)

def matrix (x : Task p m W) : Array x.Address where
  valid q := q.1 ∈ Grouped.keys x.J.x.C
  atWord := x.offset
  inj := by
    intro q h u k e
    unfold offset at e
    obtain ⟨h1,h2⟩ := Kron.block_inj
      (Numbering.labels p x.h ((highMap p m x.a).symm q.2)).isLt
      (Numbering.labels p x.h ((highMap p m x.a).symm u.2)).isLt e
    exact Prod.ext (primary_inj h k h1)
      ((highMap p m x.a).symm.injective ((Numbering.labels p x.h).injective (Fin.ext h2)))

theorem fits (x : Task p m W) (i : x.Address) (hi : x.matrix.valid i) :
    x.matrix.atWord i < x.volume :=
  Kron.block_lt (primary_lt hi) (Numbering.labels p x.h ((highMap p m x.a).symm i.2)).isLt

def Display (x : Task p m W) (site : ℕ) (y : Store) (F : x.Address → ℤ) :=
  ∀ c ∈ Grouped.keys x.J.x.C, ∀ e : Rank.Dig p x.h,
    y (site + primaryIndex x.J.x.C c * p^x.h + (Numbering.labels p x.h e).val) =
      F (c,highMap p m x.a e)

variable {x : Task p m W} {B K : ℕ} {y : Store} {F : x.Address → ℤ} {u : ℕ}

theorem displayed (h : Held (x.matrix.shift K) (u,F) (Relocate.view B y)) :
    x.Display (B+K) y F := by
  intro c hc e
  have hv := h.val (c,highMap p m x.a e) hc
  simpa only [Relocate.view,Array.shift,matrix,offset,AddEquiv.symm_apply_apply,Nat.add_assoc]
    using hv

theorem holding (h : x.Display (B+K) y F)
    (mag : ∀ a, x.matrix.valid a → (F a).natAbs ≤ u) :
    Held (x.matrix.shift K) (u,F) (Relocate.view B y) := by
  refine ⟨?_,mag⟩
  rintro ⟨c,z⟩ hc
  have hv := h c hc ((highMap p m x.a).symm z)
  simpa only [Relocate.view,Array.shift,matrix,offset,AddEquiv.apply_symm_apply,Nat.add_assoc]
    using hv

end Task
end Word3.Probe.Link.Launch
