import Candidate.Offline2087.AxisCode
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
variable {I : Type} {n : I → Nat} {s : I → Expr} {A B : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)] {f : ∀ i, A i → B i}
    {P : I → Prop} [dp : ∀ i, Decidable (P i)] {u v : ∀ i, A i → B i}
theorem branch (h : Ready n s (fun i => decide (P i)))
    (a : Apply (fun i : {i // P i} => n i.val) (fun i => s i.val) (fun i => u i.val))
    (b : Apply (fun i : {i // ¬P i} => n i.val) (fun i => s i.val) (fun i => v i.val)) :
    Apply n s (fun i => if P i then u i else v i) := by
  intro J y k x ctx t
  apply Calc.byCase (h.pull k ctx)
  · let p := fun j : {j // decide (P (k j))=false} =>
      (⟨k j.val,of_decide_eq_false j.property⟩ : {i // ¬P i})
    have r := b p (fun j => x j.val) (ctx.reindex Subtype.val) (t.pre Subtype.val)
    exact r.same (fun j => by dsimp only;rw [ite_eq_right (p j).property])
  · let p := fun j : {j // decide (P (k j))=true} =>
      (⟨k j.val,of_decide_eq_true j.property⟩ : {i // P i})
    have r := a p (fun j => x j.val) (ctx.reindex Subtype.val) (t.pre Subtype.val)
    exact r.same (fun j => by dsimp only;rw [ite_eq_left (p j).property])

theorem restrict (h : Apply n s f) (P : I → Prop) :
    Apply (fun i : {i // P i} => n i.val) (fun i => s i.val) (fun i => f i.val) :=
  fun ⦃_ _⦄ k a c q => h (fun j => (k j).val) a c q
end Offline2087.Program
