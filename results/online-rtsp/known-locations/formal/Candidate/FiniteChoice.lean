import Candidate.SameGroup
namespace OnlineRTSP.Bit
open Stack Listing Enclose Deterministic 
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}


/-- Finite branching over constants. No code or cost assumption on the result type. -/
inductive FiniteChoice (N : I → Nat) (s : I → Expr) : (I → A) → Prop
| fixed (a : A) : FiniteChoice N s (fun _ => a)
| choose {u : I → Bool} {f g : I → A} (test : Ready N s u)
    (left : FiniteChoice N s f) (right : FiniteChoice N s g) :
    FiniteChoice N s (fun i => if u i then f i else g i)

theorem FiniteChoice.same (d : FiniteChoice N s f) (e : ∀ i, f i=g i) :
    FiniteChoice N s g := by rw [←funext e];exact d

theorem FiniteChoice.thenChoose (d : FiniteChoice N s f) (k : I → A → B)
    (u : ∀ a, FiniteChoice N s (fun i => k i a)) :
    FiniteChoice N s (fun i => k i (f i)) := by
  induction d with
  | fixed a => exact u a
  | choose b _ _ l r =>
    apply (FiniteChoice.choose b l r).same
    intro i;dsimp only;split <;> rfl

theorem FiniteChoice.cost {C : I → Type} [∀ i, Codec (C i)]
    (d : FiniteChoice N s f) (k : ∀ i, A → C i)
    (u : ∀ a, Calc N s (fun i => k i a)) :
    Calc N s (fun i => k i (f i)) := by
  induction d with
  | fixed a => exact u a
  | choose b _ _ l r =>
    apply (Calc.ifThen b l r).same
    intro i;dsimp only;split <;> rfl

theorem FiniteChoice.cheapestOn (l : List A) (a : A) (cost : I → A → Rat)
    (u : ∀ a, Ready N s (fun i => cost i a)) :
    FiniteChoice N s (fun i => cheapest (cost i) a l) := by
  induction l generalizing a with
  | nil => exact .fixed a
  | cons x l ih =>
    apply (FiniteChoice.choose ((u a).ratLe (u x)) (ih a) (ih x)).same
    intro i;by_cases z : cost i a ≤ cost i x <;> simp [cheapest,z]

theorem FiniteChoice.locate (l : List A) (a : A) (test : I → A → Bool)
    (u : ∀ a, Ready N s (fun i => test i a)) :
    FiniteChoice N s (fun i => (l.find? (test i)).getD a) := by
  induction l with
  | nil => exact .fixed a
  | cons x l ih =>
    apply (FiniteChoice.choose (u x) (.fixed x) ih).same
    intro i;rw [List.find?];cases test i x <;> rfl

theorem Ready.schedule (P : Ready N s p) (Y : Ready N s X) (l : Schedule) (box : Tile) :
    FiniteChoice N s (fun i => l.find (p i) (X i) box) := by
  induction l generalizing box with
  | corner => exact .fixed cornerCodes
  | leaf _ m => exact .fixed m
  | node d l r il ir =>
    have j : Ready N s (fun i => box.earlier d (p i) (X i)) := by
      cases d
      · exact P.ratLe (P.const _)
      · exact Y.ratLe (Y.const _)
    apply (FiniteChoice.choose j (il (box.down d)) (ir (box.up d))).same
    intro i;rw [Schedule.find]

end OnlineRTSP.Bit

