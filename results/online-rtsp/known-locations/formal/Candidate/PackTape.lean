import Candidate.ExactMerge
namespace OnlineRTSP.Bit
open Stack Batch
variable {I J : Type} {n : I → Nat} {s : I → Expr}
    {α : Type} {A : I → Type} [ca : ∀ i, Codec (A i)]
    {l : ∀ i, List (A i)} {w : ∀ i,A i → Rat}

theorem Calc.pad_bins (h : Calc n s l) :
    Calc n s (fun i => (Batch.initial (l i)).map displayBin) := by
  have single := h.map (fun _ x => displayBin (Block.single x)) (by
    intro z v ctx
    have nil : Calc (fun j => n j.i) z (fun j => ([] : List (A j.i))) := PT.const v.input .tip
    exact (ctx.const true).calc.pair (v.singleton.pair nil))
  have four : Unary n s (fun _ => 4) := h.code.const (List.replicate 4 ())
  have gap := four.sub h.asDisplay.num.value
  have padded := gap.asList.calc.map (fun i _ => blankBin (A i))
    (fun _ ctx => read_empty (A:=fun j => A j.i) ctx.input)
  apply (single.append padded).same
  intro i
  simp only [Batch.initial,List.map_append,List.map_map,Function.comp_def,List.map_replicate]
  rfl

theorem Calc.batch (h : Calc n s l) (c : Apply n s w) :
    Calc n s (fun i => (Batch.pack (w i) (l i)).map displayBin) := by
  have len := h.asDisplay.num
  have fuel := len.sub (h.code.const 4)
  have base := h.pad_bins
  have done := fuel.loop (f:=fun i => Bit.compress (w i)) base base.bound
    (fun _ k _ => loop_width _ _ k)
    (fun p _ _ ctx x => x.compress (c.pull p ctx))
  apply (done.rankList c.binSum).reverse.same
  intro i
  exact (all_bins (w i) _ _ (by simp only [Batch.initial,List.length_append,
    List.length_map,List.length_replicate];omega)).symm

end OnlineRTSP.Bit

