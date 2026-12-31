import RP.SF167.SplitClock
namespace R67.Split
noncomputable section
open Finset
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M R D : Finset I} {A B S Y : Finset V} {r x y : V} {i : I}
    {p d : V → ℚ} {w : I → ℚ} {t : ℚ} {n : ℕ}
namespace Calc

/-- Marking M is needed only to prove a lower bound on total discounts. -/
def issue [QCode V] [QCode I] (s : I → Finset V) (r : V) :
    ℕ → Finset I → Finset V → (V → ℚ) → (I → ℚ) → (Finset V × (V → ℚ))
  | 0,_,_,_,_ => (∅,fun _ => 0)
  | n+1,E,A,p,w =>
    if r ∈ A then
      let D := edgeKeys s E A
      let t := nextPrice A D p w r
      let w' := cutPrice w t D
      let p' := dropAll p t
      let u := issue s r n (live E w') (live A p') p' w'
      let Y := winners s E A u.1
      (Y,award Y t u.2)
    else (∅,fun _ => 0)

omit [DecidableEq V] in
theorem empty_prices (h : Sturdy s E M A p w r) (hr : r ∉ A) :
    Prices s E M A p w r ∅ (fun _ => 0) := by
  obtain ⟨rfl,rfl,rfl,hz⟩ := h.noRoot hr
  refine ⟨Subset.refl _,?_,?_,fun _ => le_rfl,fun _ _ => rfl,?_,?_⟩
  · simp [Apart]
  · simp
  · simp [hz]
  · intro S hs hn
    exact False.elim (not_nonempty_empty (Nonempty.mono hs hn))

variable [QCode V] [QCode I]
theorem issue_ok (h : Sturdy s E M A p w r) (hn : A.card+E.card ≤ n) :
    let u := issue s r n E A p w
    Prices s E M A p w r u.1 u.2 := by
  induction n generalizing A E M p w with
  | zero =>
    exact empty_prices h (fun hr => by have := card_pos.mpr ⟨r,hr⟩;omega)
  | succ n ih =>
    rw [issue]
    split
    next hr =>
      have ht := clock h hr
      exact pay_back ht (ih ht.reduced (Nat.le_of_lt_succ (ht.decrease.trans_le hn)))
    next hr => exact empty_prices h hr

def discounts (s : I → Finset V) (r : V) (E : Finset I) (A : Finset V)
    (p : V → ℚ) (w : I → ℚ) :=
  (issue s r (A.card + E.card) E A p w).2

theorem discounts_ok (h : Sturdy s E M A p w r) :
    ∃ X, Prices s E M A p w r X (discounts s r E A p w) :=
  ⟨_,issue_ok h le_rfl⟩
end Calc
end
end R67.Split
