import RP.SF165.Stop.Cards

/-! Collect the cheapened channel cuts with the best true-price
deletion. Reoptimization is performed only after the union, with the
original prize on every surviving point. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v r : V} {p q d : V → ℚ} {w : E → ℚ} {a b t : ℚ}

namespace Body
open Cut Cut.Scan
variable {c : Scan V E} {f : Preference V} {n : ℕ}

variable {j : V} {Y₀ : Type} {A₀ : Flow V Y₀}

structure Crop (g : Net V E D) (N : Finset E) (p : V → ℚ) (c : Scan V E)
    (f : Preference V) (j : V) (B : Finset V) : Prop where
  act : Actual g N p c
  price : c.noLoss g.cost
  order : f.ordered c.p c.names
  head : f.best c.names c.root
  second : f.best (c.names.erase c.root) j
  visible : c.root ∈ c.support
  other : j ∈ c.support.erase c.root
  sub : B ⊆ c.support
  past : ∀ v ∈ c.support, v ∉ B → v = c.root

def baseline (g : Net V E D) (c : Scan V E) :=
  g.bill c.edges + c.p c.root - loss g.cost c.w c.edges

def beneficiary (g : Net V E D) (c : Scan V E) (p : V → ℚ) (f : Preference V)
    (j : V) (X : Finset V) :=
  (∑ v ∈ c.support, p v) - baseline g c -
    (∑ v ∈ c.tails j, (p v-c.lastLeaf f v)) +
    ∑ v ∈ X, (p v-c.lastLeaf f v)

namespace Crop
variable (h : Crop g N p c f j B)
include h

theorem pending : insert j (c.tails j) ⊆ B := by
  intro v hv
  by_contra hn
  have hh (v) (he : v ∈ c.support.erase c.root) (hx : v ∉ B) :=
    (mem_erase.mp he).1 (h.past v (mem_erase.mp he).2 hx)
  rcases mem_insert.mp hv with rfl|hw
  · exact hh _ h.other hn
  exact hh _ (mem_erase.mp hw).2 hn

theorem prize {X : Finset V} (hx : X ⊆ c.tails j) :
    beneficiary g c p f j X =
      (∑ v ∈ c.retainedNames f j X, p v) - baseline g c +
      ∑ v ∈ c.selected f j X, (c.lastLeaf f v - p v) := by
  rw [← h.act.price,beneficiary,c.retained_mass f j hx (mem_erase.mp h.other).1,
    c.support_mass j h.visible h.other,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,
    c.selected_credit,sum_sdiff_eq_sub hx]
  ring

theorem stable_recut (hx : X ⊆ c.tails j) :
    let S := c.retainedNames f j X
    ∃ F ⊆ c.edges, g.Stable F (Band.masked p S) ∧
      beneficiary g c p f j X ≤ (∑ v ∈ S, p v) - g.score F (Band.masked p S) ∧
      ∀ v ∈ S, v ∉ insert j X → ∀ u ∈ S, g.walk F v u → f.key u ≤ f.key v := by
  intro S
  obtain ⟨T,hT,hk,hg⟩ := gather h.act.sound h.order h.head h.price j X
  let M := c.edges \ T
  obtain ⟨F,hF,hs,he⟩ := g.stabilize (Band.mask_pos h.act.pnn S) M
  have hu : S ⊆ c.names := (retained_sub h.visible h.other hx f).trans (live_sub ..)
  refine ⟨F,hF.trans sdiff_subset,hs,?_,?_⟩
  · have hc := he _ (Subset.refl M)
    change g.score F (Band.masked p S) ≤ g.bill M + NetCost.rent g M S p at hc
    have hl := NetCost.mono h.act.pnn hu g M
    have hh : NetCost.rent g M c.names p = Cut.price c.side T c.names p := h.act.total hT
    have hf : g.bill M + g.bill T = g.bill c.edges := g.bill_diff hT
    have h₁ := h.prize hx
    rw [h₁]
    rw [Cut.gain,peak_eq h.act.sound] at hg
    change loss g.cost c.w c.edges + _ ≤ g.bill T + c.p c.root -
      Cut.price c.side T c.names c.p at hg
    unfold baseline
    rw [h.act.price] at hg ⊢
    linarith only [hg,hc,hl,hh,hf]
  intro v hv hn u hus hwalk
  exact hk v hv hn u (hu hus)
    ((h.act.read hT (hu hus) (hu hv)).mp (g.lift_walk (g.walk_symm hwalk) hF))

end Crop

end Body

end
end R65.Stop
