import RP.SF167.TreePeel
import RP.SF167.MinCostDP
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open ForestDP
namespace Anchored
variable {z : V → V} {c : ℚ}


def outsideValue (F : Finset E) (S : Finset V) (p : V → ℚ) (x : V) :=
  if g.connectedTo F S x then 0 else p x

def value (F : Finset E) (S : Finset V) (p : V → ℚ) :=
  g.bill F + g.rent F (outsideValue g F S p)

def share (S : Finset V) (p : V → ℚ) (x : V) :=
  if x ∈ S then 0 else p x
def fee (S : Finset V) (p : V → ℚ) (x y : V) := if x=y then share S p x else 0
def penalty (p : V → ℚ) := 1 + ∑ v, p v

def suitable (F : Finset E) (S : Finset V) (p : V → ℚ) (x y : V) :=
  g.walk F x y ∧ (y ∈ S ∨ p x ≤ p y)

def obligated (F : Finset E) (i : E) (v w : V) :=
  i ∈ g.path F (g.ends i).1 v ∨ i ∈ g.path F (g.ends i).2 w

def interaction (F : Finset E) (p : V → ℚ) (i : E) (v w : V) :=
  if v=w then g.cost i else if obligated g F i v w then penalty p else 0

def inputs (F : Finset E) (S : Finset V) (p : V → ℚ) : Input V E ℚ where
  ends := g.ends
  vertices := univ.toList
  allowed x := (univ.filter (suitable g F S p x)).toList
  pairCost := interaction g F p

def labelling (F : Finset E) (S : Finset V) (p : V → ℚ) (z : V → V) :=
  energy (inputs g F S p) univ F (fee S p) z

def kept (F : Finset E) (z : V → V) :=
  F.filter fun e => z (g.ends e).1=z (g.ends e).2

def consistent (F : Finset E) (z : V → V) :=
  ∀ i ∈ F, obligated g F i (z (g.ends i).1) (z (g.ends i).2) →
    z (g.ends i).1=z (g.ends i).2

theorem allowed (F : Finset E) (S : Finset V) (p : V → ℚ) (x y : V) :
    y ∈ (inputs g F S p).allowed x ↔ suitable g F S p x y := by
  simp only [inputs,mem_toList,mem_filter,mem_univ,true_and]

theorem valid (F : Finset E) (S : Finset V) (p : V → ℚ) : Valid (inputs g F S p) := by
  refine ⟨fun v => by simp [inputs],fun v => (allowed _ _ _ _ _ _).mpr ?_⟩
  exact ⟨g.walk_self _ _,.inr le_rfl⟩

omit [DecidableEq V] [Fintype V] in
theorem value_nn (hp : ∀ x, 0 ≤ p x) (F : Finset E) (S : Finset V) (v : V) :
    0 ≤ outsideValue g F S p v := by unfold outsideValue; split <;> first | exact le_rfl | exact hp _

omit [Fintype V] in
theorem kept_same (hw : g.walk (kept g F z) x y) : z x=z y := by
  unfold walk at hw
  induction hw with
  | refl => rfl
  | @snoc u v _ he ih =>
    obtain ⟨i,hi,h1⟩ := he
    have hx := (mem_filter.mp (show i ∈ kept g F z by simpa [paid] using hi)).2
    change g.ends i = (u,v) ∨ g.ends i=(v,u) at h1
    rcases h1 with h|h
    · exact ih.trans (by simpa [h] using hx)
    exact ih.trans (by simpa [h] using hx.symm)
end Anchored

end
end R67.Net
