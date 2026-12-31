import RP.SF167.TrialReplay

/-! The name-priority hypothesis used for simultaneous ordered discounts. -/

namespace R65.Stop
noncomputable section
open R67 R67.Net Finset
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P Q F : Finset E} {h : History E}
    {O S B : Finset V} {p q : V → ℚ} {rank : V → ℕ}
    {Z : Finset (TrialID V E)} {t : ℚ}

/-- The set O of potential grantors stays fixed throughout the history. -/
def Retires (g : Net V E D) (O : Finset V) (rank : V → ℕ)
    (P : Finset E) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y, x ≠ y → rank x ≤ rank y → y ∈ O → y ∉ S →
    ∃ z ∈ S, g.walk P y z ∧ rank x < rank z

inductive Priority (g : Net V E D) (O : Finset V) (rank : V → ℕ) :
    Finset E → History E → Finset V → (V → ℚ) → Prop
  | done {P : Finset E} (closed : g.serves P) : Priority g O rank P .done ∅ (fun _ => 0)
  | tick {P : Finset E} {i : E} {t : ℚ} {h : History E} {S B : Finset V} {p : V → ℚ}
      (nn : 0 ≤ t) (now : g.Leaders P S) (ord : Retires g O rank P S)
      (sub : B ⊆ S) (tail : Priority g O rank (insert i P) h B p) :
      Priority g O rank P (.tick i t h) S (payNow t S p)

omit [Fintype V] in
theorem Priority.roster (a : Priority g O rank P h S p) : g.Roster P h S p := by
  induction a with
  | done hd => exact .done hd
  | tick ht hn _ hb _ ih => exact .tick ht hn hb ih

end
end R65.Stop
