import RP.SF165.Stop.InputBoard
import RP.SF165.Public.Frame

/-! The protected interval really has positive length. Consequently
the initial protected group also contains all mergers exactly at its
lower endpoint. Strict-before at that lower endpoint alone would not
justify this statement. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

def Shelter (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) : Prop :=
  ∀ U ∈ g.parts F, ∀ W ∈ g.parts F, U ≠ W →
    (a U).s < (a U).b p U → (a U).s < peak p W →
      ∃ t, (a U).s < t ∧ ¬reaches g F K U W t

namespace Transfer
variable {d : Domain V E D} {P : Finset E} {h : History E} {ρ : D → ℕ}
    {Y₀ : ℚ} {T₀ : Finset (Era V E)} {Z : Finset (TrialID V E)}

theorem lift_shelter (hs : Shelter d.g F K d.p a) :
    Shelter d.net (realIds V F) (realIds V K) d.p a := by
  unfold Shelter
  rw [show d.net.parts (realIds V F) = d.g.parts F from real_parts d.g F]
  intro U hu W hw hn hb hp
  obtain ⟨s,ht,hno⟩ := hs U hu W hw hn hb hp
  exact ⟨s,ht,fun h' => hno (reaches_map h')⟩

variable [Fintype D]

theorem solid (hs : R65.Public.Scene g P F h S p ρ Y₀ T₀ Z)
    (ha : R65.Public.Allocation g P F S p ρ T₀ a)
    (hU : U ∈ g.parts (P ∪ F)) (hW : W ∈ g.parts (P ∪ F)) (hne : U ≠ W)
    (hb : (a U).s < (a U).b p U) (hm : (a U).s < peak p W) :
    ∃ t, (a U).s < t ∧ ¬met g P F h Z U W t := by
  rw [ha.cutoff] at hb hm ⊢
  obtain ⟨r,hr,h₁,he,_⟩ := hs.first_private (ha.valid _ hU) hb
  refine ⟨2*r.finish,?_,?_⟩
  · rw [he];linarith only [r.positive]
  intro h'
  have hC := hs.same_after hr hU hW le_rfl h'
  have hc := (hs.top_live hr).mpr (he ▸ hm)
  have hp : 0 < Era.count g P F r W := hc.trans (hs.owned_count hr hW)
  exact hne ((Era.private_iff.mp h₁.1).2 W hp hC.symm).symm

variable [Fintype E]
theorem scene (hs : R65.Public.Scene g P F h S p ρ Y₀ T₀ Z)
    (ha : R65.Public.Allocation g P F S p ρ T₀ a)
    (hf : g.Minimal P F) :
    let d := problem g P h p (R65.Public.rank g ρ)
    ∃ R K, Board d.net d.stock R K p (R65.Public.rank g ρ) a (g.bill F)
      (R65.Public.Meter.read g P F T₀ ρ a) ∧ Shelter d.net R K p a := by
  intro d
  obtain ⟨H,hw⟩ := g.wood_of_minimal hf
  have hi := hs.bridge ha
  refine ⟨_,_,lift_board (d:=d) (board hi hw),lift_shelter (d:=d) ?_⟩
  change Shelter (weighted g P h) (realIds V H) Z p a
  unfold Shelter
  rw [show (weighted g P h).parts (realIds V H) = _ from same_parts hw]
  intro U hU W hW hn hb hp
  obtain ⟨s,ht,hno⟩ := solid hs ha hU hW hn hb hp
  exact ⟨s,ht,fun h' => hno (earlier hi hw h')⟩

end Transfer

end
end R65.Stop
