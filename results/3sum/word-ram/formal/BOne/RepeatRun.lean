import BOne.RepeatStep

/-! Variable and constant budgets for repeated computation on a
bounded live vector. The program is selected before any loop length. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace BOne.Arrays.Iter
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N M S B L U : X → ℕ} {T : X → ℕ → ℕ}
  {f : (x : X) → ℕ → Fin (M x) → ℤ}

def price (N M L : X → ℕ) (T : X → ℕ → ℕ) (x : X) :=
  L x + Tour.volume (fun i => T x i + M x) (N x)

theorem start (g : Fill.Free C B (area M S))
    (room : ∀ {x D m}, C.ready x D m → C.first+2 ≤ C.fence x)
    (hb : NatFast C B) (hn : NatFast C N) (hm : NatFast C M) (hs : ∀ x, M x ≤ S x)
    (h : Safe C N f) (step : Step C N S T f) (init : Can C (area M S) L (first N f)) :
    Does C (price N M L T) (Done C B (area M S) (last f)) := by
  have arm := advance g room hb hn hm hs h step
  have proc := (turn N g f).run (cost:=fun x i => T x i + M x)
    ((forget _ _ _).nat hn) arm
  refine Does.seq (init.at_base hb g) proc (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro x D m y _ r
    obtain ⟨a,b⟩ := g.place r.1
    exact ⟨r.1,a,(Nat.add_le_add_left (Nat.le_add_right ..) _).trans b,r.2.2⟩
  · intro x D m y z _ a b
    exact ⟨b.data,fun j l r => (b.frame j l r).trans (a.2.1 j l r),b.table⟩

theorem run (hn : NatFast C N) (hm : NatFast C M) (hs : ∀ x, M x ≤ S x)
    (h : Safe C N f) (init : Can C (area M S) L (first N f)) (step : Step C N S T f) :
    Can C (area M S) (price N M L T) (last f) := by
  intro Y E π e b hb g
  have i := prev E (E.first+2)
  have l := e.chain i
  apply roomy (E.first+2)
  refine start (N:=N ∘ π) (M:=M ∘ π) (S:=S ∘ π) (L:=L ∘ π)
    (T:=T ∘ π) (f:=fun y => f (π y)) (enough_free g _) (fun r => r.2)
    (i.nat hb) (l.nat hn) (l.nat hm) (fun _ => hs _) ?_ ?_ ?_
  · obtain ⟨d,w⟩ := h
    refine ⟨d,fun y a ha j => ?_⟩
    rw [l.n];exact w _ a ha j
  · intro Z H ρ u j hj r
    exact step (l.chain u) j hj r
  · exact init.pull l

theorem uniform (hn : NatFast C N) (hm : NatFast C M) (hs : ∀ x, M x ≤ S x)
    (h : Safe C N f) (init : Can C (area M S) L (first N f))
    (step : Step C N S (fun x _ => U x) f) :
    Can C (area M S) (fun x => L x + N x*(U x + M x+1)) (last f) := by
  have eq : price N M L (fun x _ => U x) = fun x => L x + N x*(U x + M x+1) := by
    funext x
    simp [price,Tour.volume]
  rw [←eq]
  intro Y E π e
  exact run (T:=fun x _ => U x) (S:=S) (L:=L) (f:=f) hn hm hs h init step e

end BOne.Arrays.Iter
