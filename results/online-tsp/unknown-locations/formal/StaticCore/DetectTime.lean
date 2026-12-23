import StaticCore.OddBits
namespace OnlineRTSP.Bit
open Stack Network Join Cut
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V E : I → Type}
    [cv : ∀ i, Codec (V i)] [ce : ∀ i, Codec (E i)]
    [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs : ∀ i, List (V i)} {l : ∀ i, List (E i)}
    {p : ∀ i, Instance (V i) (E i)} {x : ∀ i, E i → Rat}
    {a b : ∀ i, V i} {t : ∀ i, List (V i)}


theorem CutInput.targets (h : CutInput n s vs l p x)
    (q : Calc n s (fun i => (p i).target)) :
    Calc n s (fun i => selected (vs i) (p i)) := by
  unfold Cut.selected
  apply h.vert.data.filter
  intro z a ctx
  exact (q.pull Visit.i ctx).toggle a.atPoint

theorem CutInput.detect (h : CutInput n s vs l p x)
    (q : Calc n s (fun i => (p i).target)) :
    Calc n s (fun i => (Stored.detector (vs i) (p i) (l i) (x i)).map (Stored.save (vs i))) := by
  have t := h.targets q
  have yes := (h.vert.data.code.const true).calc
  have all : Apply n s (fun i (_ : V i) => true) := yes.constant
  have left := t.toggle all
  apply (Calc.ifThen left (h.vert.data.save all).some (h.search t)).same
  intro i
  simp only [Stored.detector,fromCuts,cutAnswer]
  split <;> rfl

theorem CutInput.rational (h : CutInput n s vs l p x)
    (q : Calc n s (fun i => (p i).target)) :
    Calc n s (fun i => (Flow.detect (vs i) (p i) (l i) (x i)).map (Stored.save (vs i))) :=
  (h.detect q).same (fun i => by rw [Stored.detector_eq _ (h.vert.full i)])

end OnlineRTSP.Bit
