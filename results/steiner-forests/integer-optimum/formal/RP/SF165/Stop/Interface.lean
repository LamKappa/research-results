import RP.SF165.Stop.Priority
import RP.SF165.Core.ClockDef
import RP.SF167.Groups

/-! Common data of one actual ordinary history and one minimal completion.
Only the priority data are available to the stopping algorithm. -/

namespace R65.Stop
noncomputable section
open R67 R67.Net Finset
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P Q F : Finset E} {h : History E}
    {O S B : Finset V} {p q : V → ℚ} {rank : V → ℕ}
    {Z : Finset (TrialID V E)} {t : ℚ}

structure Crown (V : Type) where
  v : V
  j : V
  u : V
  s : ℚ
  lead : ℚ

namespace Crown

def b (a : Crown V) (p : V → ℚ) (U : Finset V) := peak p (U.erase a.v)
def c (a : Crown V) (p : V → ℚ) (U : Finset V) := peak p ((U.erase a.v).erase a.j)
def above (a : Crown V) (p : V → ℚ) (U : Finset V) :=
  a.b p U - max (a.c p U) (p a.u)

structure Valid (a : Crown V) (O : Finset V) (p : V → ℚ) (rank : V → ℕ)
    (U : Finset V) : Prop where
  s_nn : 0 ≤ a.s
  s_le : a.s ≤ a.b p U
  lead_nn : 0 ≤ a.lead
  lead_le : a.lead ≤ a.b p U
  head : a.v ∈ U ∧ p a.v = peak p U
  active : 0 < peak p U →
    a.j ∈ U.erase a.v ∧ p a.j = a.b p U ∧
    a.u ∈ U.erase a.v ∧ a.u ∈ O ∧ 0 < p a.u ∧ rank a.v ≤ rank a.u ∧
    (p a.u < a.b p U → rank a.j ≤ rank a.u)
  solo : a.s < a.b p U → a.c p U ≤ a.s

end Crown

/-- Only links strictly before the threshold are needed for these
separation claims. At an event height there is no charge. -/
def before (g : Net V E D) (P F : Finset E) (h : History E)
    (K : Finset (TrialID V E)) (t : ℚ) :=
  realIds V (P ∪ F) ∪ K.filter fun e => g.virtualFee h P e < t

def met (g : Net V E D) (P F : Finset E) (h : History E)
    (K : Finset (TrialID V E)) (U W : Finset V) (t : ℚ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ W, g.overlay.walk (before g P F h K t) x y

structure Interface (g : Net V E D) (P F : Finset E) (h : History E)
    (S : Finset V) (p : V → ℚ) (rank : V → ℕ) (x : Exposure)
    (K : Finset (TrialID V E)) (a : Finset V → Crown V) : Prop where
  history : g.Groups P h S p (realIds V (P ∪ F)) K x.G
  owners : ∀ U ∈ g.parts (P ∪ F), (a U).Valid S p rank U
  first : (∑ U ∈ g.parts (P ∪ F), peak p U) = x.S1
  second : (∑ U ∈ g.parts (P ∪ F), (a U).b p U) = x.S2
  rank_gap :
    (∑ U ∈ g.parts (P ∪ F), ((a U).b p U - min ((a U).b p U) (p (a U).u))) =
      x.H2 + x.H3
  two :
    (∑ U ∈ g.parts (P ∪ F), max 0 ((a U).above p U)) = x.H2
  unprotected :
    (∑ U ∈ g.parts (P ∪ F), max 0 ((a U).s - (a U).lead)) ≤ x.Ea + x.H2 + x.H3
  unique : ∀ U ∈ g.parts (P ∪ F), ∀ W ∈ g.parts (P ∪ F), U ≠ W →
    ¬met g P F h K U W (min (a U).lead (a W).lead)
  solitary : ∀ U ∈ g.parts (P ∪ F), ∀ W ∈ g.parts (P ∪ F), U ≠ W →
    (a U).s < (a U).b p U → (a U).s < peak p W → ¬met g P F h K U W (a U).s

end
end R65.Stop
