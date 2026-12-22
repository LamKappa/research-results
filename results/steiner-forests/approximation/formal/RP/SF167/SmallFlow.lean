import RP.SF167.SmallForm
import RP.SF167.LPSize
namespace R67.Matrix
open Finset
variable {V E D X : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]
    (g : Net V E D) {d : ℕ} {B : ℚ} {es : List E} {a : Front E D}

theorem small_bit (x y : Bit) (hb : 1 ≤ B) : Narrow d B (oneBit x-oneBit y) := by
  unfold oneBit
  have hn := Narrow.zero d (zero_le_one.trans hb)
  have ho := Narrow.one d hb
  split <;> split <;> first | simpa using hn | simpa using ho | simpa using ho.neg

theorem small_negative (i : X) (hb : 1 ≤ B) :
    Small d B (Form.times (-1) (Form.var i)) := by
  constructor
  · simpa [Form.times,Form.var] using Narrow.zero d (zero_le_one.trans hb)
  intro p hp
  have ht : p=(i,-1) := by simpa [Form.times,Form.var] using hp
  simpa only [ht] using (Narrow.one d hb).neg

omit [DecidableEq D] [DecidableEq E] [Fintype D] [QCode D] in
theorem small_root (hb : 1 ≤ B) : SlimRows d B (root E D) := by
  apply SlimRows.block
  intro e
  apply SlimRows.cons (Small.var _ hb) (Small.cst (Narrow.one _ hb))
  exact SlimRows.cons (Small.var _ hb) (Small.var _ hb) SlimRows.nil

omit [DecidableEq D] [DecidableEq E] in
theorem small_flow (hb : 1 ≤ B) (P : Finset E) : SlimRows d B (supports g P) := by
  have hn := zero_le_one.trans hb
  refine SlimRows.append ?_ (SlimRows.block ?_)
  · apply SlimRows.block
    intro e
    have hcap : Narrow d B (capacity g P e) := by
      unfold capacity;split
      · exact Narrow.zero _ hn
      exact Narrow.one _ hb
    apply SlimRows.cons (Small.cst (Narrow.zero _ hn)) (Small.var _ hb)
    exact SlimRows.cons (Small.var _ hb) (Small.cst hcap) SlimRows.nil
  intro j
  refine SlimRows.append (SlimRows.block ?_) (SlimRows.block ?_)
  · intro i
    apply SlimRows.cons (small_negative _ hb) (Small.var _ hb)
    exact SlimRows.cons (Small.var _ hb) (Small.var _ hb) SlimRows.nil
  intro v
  let l := mark g P v
  have h1 : Small d B (Form.constant (X:=Id E D) (g.required l j)) :=
    Small.cst (small_bit _ _ hb)
  have h2 : Small d B (Form.sum univ (Id.flow j) (g.delta l)) :=
    Small.summands _ _ hn (fun _ => small_bit _ _ hb)
  exact SlimRows.cons h1 h2 (SlimRows.cons h2 h1 SlimRows.nil)

end R67.Matrix
