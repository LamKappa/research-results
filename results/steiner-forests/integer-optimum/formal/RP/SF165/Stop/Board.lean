import RP.SF165.Stop.Interface
import RP.SF165.Stop.Mesh
import RP.SF167.PathMask
import RP.SF167.ForestEuler

/-! One physical comparison board. F is a spanning forest of real
prefix and completion IDs. K is the separate list of virtual trial
connections. Their union is acyclic. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

def light (g : Net V E D) (K : Finset E) (b : ℚ) :=
  K.filter fun e => g.cost e < b

def reaches (g : Net V E D) (F K : Finset E) (U W : Finset V) (b : ℚ) :=
  ∃ x ∈ U, ∃ y ∈ W, g.walk (F ∪ light g K b) x y

structure Board (g : Net V E D) (N F K : Finset E) (p : V → ℚ)
    (rank : V → ℕ) (a : Finset V → Crown V) (t : ℚ) (o : Exposure) : Prop where
  nn : ∀ v, 0 ≤ p v
  materials : F ∪ K ⊆ N
  forest : g.forest (F ∪ K)
  separate : Disjoint F K
  book : g.bill F = t
  quota : g.bill K + g.rent (F ∪ K) p = o.G
  sides : ∀ e ∈ K, g.cost e ≤ p (g.ends e).1 ∧ g.cost e ≤ p (g.ends e).2
  owners : ∀ U ∈ g.parts F, (a U).Valid (live univ p) p rank U
  first : (∑ U ∈ g.parts F, peak p U) = o.S1
  second : (∑ U ∈ g.parts F, (a U).b p U) = o.S2
  missing : (∑ U ∈ g.parts F, ((a U).b p U - min ((a U).b p U) (p (a U).u))) =
    o.H2+o.H3
  two : (∑ U ∈ g.parts F, max 0 ((a U).above p U)) = o.H2
  allowance : (∑ U ∈ g.parts F, max 0 ((a U).s-(a U).lead)) ≤ o.Ea+o.H2+o.H3
  unique : ∀ U ∈ g.parts F, ∀ W ∈ g.parts F, U ≠ W →
    ¬reaches g F K U W (min (a U).lead (a W).lead)
  solo : ∀ U ∈ g.parts F, ∀ W ∈ g.parts F, U ≠ W →
    (a U).s < (a U).b p U → (a U).s < peak p W → ¬reaches g F K U W (a U).s

namespace Board
variable (h : Board g N F K p rank a t o)
include h

theorem real : g.forest F := g.forest_sub h.forest subset_union_left

theorem local_tree (U : Finset V) : g.forest (g.partEdges F F U) :=
  g.forest_sub h.real (g.owned_sub ..)

theorem root (hU : U ∈ g.parts F) : (a U).v ∈ U ∧ p (a U).v = peak p U :=
  (h.owners _ hU).head

theorem b_cap (hU : U ∈ g.parts F) : (a U).b p U ≤ peak p U :=
  peak_le ((h.nn _).trans_eq (h.root hU).2) fun _ hv => le_peak _ (mem_erase.mp hv).2

theorem b_nn (hU : U ∈ g.parts F) : 0 ≤ (a U).b p U :=
  (h.owners _ hU).s_nn.trans (h.owners _ hU).s_le

theorem s_cap (hU : U ∈ g.parts F) : (a U).s ≤ peak p U :=
  (h.owners _ hU).s_le.trans (h.b_cap hU)

theorem s_eq {t₀ : ℚ} (hU : U ∈ g.parts F) (hx : x ∈ U)
    (h₁ : t₀ < p x) (h₂ : (a U).s ≤ t₀) (h₃ : t₀ < (a U).b p U) :
    (a U).b p U ≤ p x := by
  by_cases he : x = (a U).v
  · rw [he,(h.root hU).2];exact h.b_cap hU
  have hu := (h.owners _ hU).active (lt_of_le_of_lt (h.owners _ hU).s_nn
    ((h₂.trans_lt h₃).trans_le (h.b_cap hU)))
  by_cases hj : x = (a U).j
  · rw [hj,hu.2.1]
  have hc : p x ≤ (a U).c p U :=
    le_peak _ (mem_erase.mpr ⟨hj,mem_erase.mpr ⟨he,hx⟩⟩)
  exact False.elim (h₁.not_ge ((hc.trans ((h.owners _ hU).solo (h₂.trans_lt h₃))).trans h₂))

theorem distinct (he : e ∈ K) :
    g.block F (g.ends e).1 ≠ g.block F (g.ends e).2 := by
  intro eq
  have hh : F ⊆ (F ∪ K).erase e := fun _ hi => mem_erase.mpr
    ⟨fun heq => disjoint_left.mp h.separate hi (heq.symm ▸ he),mem_union_left _ hi⟩
  exact h.forest _ (mem_union_right _ he) (g.lift_walk (g.block_eq.mp eq) hh)

end Board

end
end R65.Stop
