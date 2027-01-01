import RP.SF165.Sale.Fund
import RP.SF167.WrittenLP
/-!
The recursive support and local price conditions in Sections 3.2--3.3.
Here the data are parameters. Later they are instantiated with actual
growth, the pre-replay mean and the orders of the deterministic solver.
-/
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D]
  (g : Net V E D) (a : R67.Front E D) (av : Finset E → ℚ) (es : List E)

def invoice (P : Finset E) (t : R65.Sale.Slot) :=
  Sale.receipt (a P) g (R67.LP.y g es P) t

def nextP (P : Finset E) (t : R65.Sale.Slot) := P ∪ (invoice g a es P t).buy

def pricesOK (P : Finset E) (T A : ℚ) (w : Mask D → ℚ) : Prop :=
  let Y := g.ordinaryY es P
  0 ≤ A ∧
  av P ≤ 2*Cfg.μ*Cfg.u*Y + (Clock.k'+Clock.err)*T + Cfg.μ*Cfg.p*A ∧
  Cfg.p*A + Cfg.p*(a P).C g - Sale.J*(a P).earned w ≤
    2*Cfg.u*(T-Y)+Cfg.ν*T

def fits (P : Finset E) (w : Mask D → ℚ) : Prop :=
  ∀ i, 0 ≤ w i ∧ w i ≤ Sale.refundCap*R67.LP.y g es P i

def lift : ℕ → Finset E → (E → ℚ) → Prop
  | 0,P,x => g.Supports P x
  | n+1,P,x => g.Supports P x ∧ (¬g.serves P →
      ∃ (w : Mask D → ℚ) (A : ℚ), fits g es P w ∧ pricesOK g a av es P (g.value x) A w ∧
      ∀ t : R65.Sale.Slot, ∃ z : E → ℚ, (∀ e, z e ≤ x e) ∧
        g.value z + (∑ i ∈ (invoice g a es P t).claim,w i) ≤ g.value x ∧
        lift n (nextP g a es P t) z)

/-- The original coordinates are retained even when the support used for the
first flows need not include every original edge, in particular a loop. -/
def projection (n : ℕ) (X : E → ℚ) : Prop :=
  (∀ e,X e ≤ 1) ∧ ∃ x : E → ℚ, (∀ e,x e ≤ X e) ∧ g.Supports ∅ x ∧
    (g.possible → ∃ z : E → ℚ, (∀ e,z e ≤ x e) ∧ lift g a av es n g.free z)

end
end R65.Journal

