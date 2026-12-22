import RP.SF167.SmallFlow
namespace R67.Matrix
open Finset
variable {V E D X : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {d : ℕ} {B : ℚ} {es : List E} {a : Front E D}
    {P : Finset E} (h : NodeGrid g es a d B P)
include h

omit [DecidableEq D] in
theorem small_total (v : E → Id E D) : Small d B (total g v) :=
  Small.summands _ _ (zero_le_one.trans h.limit) h.cost

omit [DecidableEq D] in
theorem small_control : SlimRows (d*layer) (8*B) (control g a es P) := by
  obtain ⟨hk,hh,hu,hs,hj,hc⟩ := fixed_prices
  have h1 := h.limit
  have h2 : B ≤ 8*B := by linarith
  have ht := small_total h Id.edge
  have hy := h.volume
  have hv : Small d B (Form.var (Id.top : Id E D)) := Small.var _ h1
  have hl := hv.times hk
  have hw : Small d B (earnings g a es P) :=
    Small.summands _ _ (zero_le_one.trans h1) h.sales
  have first := ((((Small.cst (hy.scale hu)).plus (ht.times hh)).plus hl).shift (hy.scale hs))
  have second := (hl.shift (h.cash.embed layer)).plus (hw.times hj)
  have third := ((ht.shift hy.neg).times hu).plus (ht.times hc)
  dsimp only [control]
  refine SlimRows.cons ((hv.embed _).widen h2) (Small.cst ((hy.embed _).increase h2)) ?_
  refine SlimRows.cons (Small.cst (((h.bill _).embed _).increase h2)) (first.widen (by linarith)) ?_
  exact SlimRows.cons (second.widen (by linarith)) (third.widen (by linarith)) SlimRows.nil

omit [DecidableEq D] in
theorem small_limits : SlimRows (d*layer) (8*B) (limits g es P) := by
  have h1 := h.limit
  have h2 : 1 ≤ 8*B := by linarith
  apply SlimRows.block
  intro σ
  refine SlimRows.cons (Small.cst (Narrow.zero _ (zero_le_one.trans h2))) (Small.var _ h2) ?_
  exact SlimRows.cons (Small.var _ h2)
    (Small.cst (((h.exposure _).embed layer).increase (by linarith))) SlimRows.nil

omit [DecidableEq D] in
theorem small_gate (i : Slot) : SlimRows (d*layer) (8*B) (gate g a es P i) := by
  have h1 := h.limit
  have h2 : 1 ≤ 8*B := by linarith
  refine SlimRows.append (SlimRows.block ?_) ?_
  · exact fun _ => SlimRows.cons (Small.var _ h2) (Small.var _ h2) SlimRows.nil
  have hr : Small d B (rebate g a es P i) :=
    Small.summands _ _ (zero_le_one.trans h1) (fun _ => Narrow.one _ h1)
  have ht := small_total h Id.edge
  have ha := (ht.rename (Id.child i)).plus hr
  exact SlimRows.cons ((ha.embed layer).widen (by linarith))
    ((ht.embed layer).widen (by linarith)) SlimRows.nil


end R67.Matrix
