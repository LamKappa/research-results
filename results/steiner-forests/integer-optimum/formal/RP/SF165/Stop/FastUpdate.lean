import RP.SF165.Stop.FastState
import RP.SF165.Stop.FastSlots
import RP.SF165.Stop.Recompute

/-! Computing the next declared equivalence, paid edge set and
per-point cap from a supplied list of public contracts. -/

namespace R65.Stop.Fast
noncomputable section
open QCode Finset R67 R67.Net Tempo.Joint
open scoped Classical
variable {I J : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word} {y : J → Tempo.Word} {j : J → I}
  {V E D : I → Type}
  [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
  [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
  [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)]
  {g : ∀ i,Net (V i) (E i) (D i)} {P N F : ∀ i,Finset (E i)}
  {S U L : ∀ i,Finset (V i)} {p q : ∀ i,V i → ℚ}
  {a b c : I → ℚ} {u v : ∀ i,V i}

variable {l : ∀ i,List (Contract (V i) (E i))}

omit [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] in
theorem seen (hl : Ready m x l) :
    Ready m x (fun i => Domain.seen (l i)) :=
  cover (V:=V) (W:=fun i => Contract (V i) (E i)) (area:=fun _ a => a.1.2) (fun ⦃_ _ _⦄ _ _ h => h.proj1.proj2) hl

omit [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] in
theorem relate (hl : Ready m x l) :
    Ready m x (fun i => Domain.relate (l i)) :=
  cover (V:=fun i => V i × V i) (W:=fun i => Contract (V i) (E i))
    (area:=fun _ a => a.1.2 ×ˢ a.1.2)
    (fun ⦃_ _ _⦄ _ _ h => h.proj1.proj2.productSet h.proj1.proj2) hl

namespace InHand
variable {d : ∀ i,Domain (V i) (E i) (D i)} (h : InHand m x d)
    {s : ∀ i,State (V i) (E i)}
include h

omit [∀ i,DecidableEq (V i)] in
theorem load (hl : Ready m x l) :
    Ready m x (fun i => Domain.load (l i)) :=
  cover (V:=E) (W:=fun i => Contract (V i) (E i)) (area:=fun _ a => a.1.1.toLeft)
    (fun ⦃_ _ _⦄ r _ hw => left_part (h.graph.edges.via r) hw.proj1.proj1) hl

omit [∀ i,DecidableEq (E i)] in
theorem chosen (hl : Ready m x l) (hv : Ready m x v) :
    Ready m x (fun i => Domain.chosen (d i).p (l i) (v i)) := by
  have hu := hl.filter (fun i w => v i ∈ w.1.2)
    (fun r _ hw _ => (hv.via r).setMem hw.proj1.proj2)
  have he := (hu.map (fun _ w => w.2.2) (fun _ _ hw _ => hw.proj2.proj2)).toSet
  exact ((h.graph.points.readTable h.price hv).insert he).minimum fun _ => insert_nonempty _ _

omit [∀ i,DecidableEq (E i)] in
theorem updated (hs : Ready m x s) (hl : Ready m x l) :
    Ready m x (fun i => (d i).updated (s i) (l i)) := by
  apply h.graph.points.table
  intro J j y r v hv
  have a := h.via r
  have b := hs.via r
  have z := hl.via r
  have hp := a.graph.points.readTable a.price hv
  have hf := a.graph.points.readTable b.proj2.proj2 hv
  exact (hv.setMem b.proj1.proj2).ite (((a.who b hv).setMem (seen z)).ite hp hf)
    (a.chosen z hv)

theorem action (hs : Ready m x s) (hl : Ready m x l) :
    Ready m x (fun i => (d i).applyBatch (s i) (l i)) :=
  ((hs.proj1.proj1.union (h.load hl)).zip (hs.proj1.proj2.union (seen hl))).zip
    ((hs.proj2.proj1.union (relate hl)).zip (h.updated hs hl))

end InHand

end
end R65.Stop.Fast
