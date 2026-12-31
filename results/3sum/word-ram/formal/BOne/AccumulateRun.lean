import BOne.Accumulate

/-! Explicit clocks and spans for signed vector accumulation. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace BOne.Arrays
open Word3 Word3.Ram Finset
variable {X : Type} {C : Context X} {N M S T : X → ℕ}
  {f : (x : X) → Fin (N x) → Fin (M x) → ℤ}

theorem Can.replace {g : (x : X) → Fin (M x) → ℤ} {h : (x : X) → Fin (M x) → ℤ}
    (a : Can C S T g) (p : ∀ x j, g x j = h x j) : Can C S T h := by
  rw [show h = g by exact funext fun x => funext fun j => (p x j).symm]
  exact a

theorem step_sum (hm : NatFast C M) (hs : ∀ x, M x ≤ S x) (sm : Modest C f)
    (cmd : Rows C S T f) :
    Iter.Step C N (Iter.area M S) (fun x _ => T x + M x) (later f) := by
  intro Y E π e i hi old
  have size : Small E (N:=M ∘ π) (fun y => f (π y) (i y)) := by
    obtain ⟨u,h⟩ := sm
    exact ⟨u,fun y j => by rw [e.n];exact h _ _ _⟩
  refine join (W:=M ∘ π) (L:=M ∘ π) (S:=S ∘ π) (T:=T ∘ π) (N:=M ∘ π) (U:=M ∘ π)
    (f:=fun y => f (π y) (i y)) (g:=fun y => later f (π y) (i y).val)
    (cmd e i hi) size (fun _ => hs _) (e.nat hm) ?_
  intro Z H ρ k new
  refine pointwise (k.nat (e.nat hm)) ?_
  intro R A σ b j hj
  exact ((new b j hj).add (old (k.chain b) j hj)).change fun x =>
    (later_add f (π (ρ (σ x))) (i (ρ (σ x))) (j x)).symm

def sumCost (N M T : X → ℕ) (x : X) := M x+N x*(T x+M x+M x+1)
def sumSpace (M S : X → ℕ) := Iter.area M (Iter.area M S)

theorem accumulate (hn : NatFast C N) (hm : NatFast C M) (hs : ∀ x, M x ≤ S x)
    (sm : Modest C f) (cmd : Rows C S T f) :
    Can C (sumSpace M S) (sumCost N M T) (total f) := by
  have start : Can C (sumSpace M S) M (Iter.first N (later f)) := by
    refine Can.enlarge (U:=sumSpace M S) (S:=M) (T:=M) ?_ (fun _ => Nat.le_add_right ..) (fun _ => le_rfl)
    refine pointwise hm ?_
    intro Y E π e j _
    exact (Ram.Fast.const E 0).change fun y => (later_zero f (π y) (j y)).symm
  have go : Can C (sumSpace M S) (sumCost N M T) (Iter.last (later f)) :=
    Iter.uniform (U:=fun x => T x + M x) (S:=Iter.area M S) (L:=M)
      hn hm (fun _ => Nat.le_add_right ..) (sm.safe hn) start (step_sum hm hs sm cmd)
  exact go.replace (h:=total f) fun x j => by simp [Iter.last,total,later]

end BOne.Arrays
