import RP.SF165.Stop.Parts
import RP.SF165.Stop.Tail
import RP.SF165.Stop.Harvest
import RP.SF165.Stop.OfferGain

/-! An analysis-only stable component. Its only already paid point,
if present, is a true maximal-prize representative. This condition is
passed to each stable child after every simultaneous recut. -/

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

structure Sound (g : Net V E D) (N : Finset E) (p : V → ℚ) (f : Preference V)
    (F : Finset E) (S B : Finset V) : Prop where
  sub : F ⊆ N
  forest : g.forest F
  links : g.joins F S
  stable : Stands g F S p
  positive : ∀ v ∈ S, 0 < p v
  order : f.ordered p S
  pending : B ⊆ S
  paid : ∀ v ∈ S, v ∉ B → f.best S v

theorem simple (hp : ∀ v, 0 ≤ p v) (h : Sound g N p f F S B)
    (hr : f.best S r) :
    ∃ c, Actual g N p c ∧ c.names = S ∧ c.support = S ∧ c.edges = F ∧
      c.root = r ∧ c.q = p ∧ c.w = g.cost := by
  obtain ⟨u,hu⟩ := Mesh.exists_mesh (S.image p ∪ F.image g.cost)
  have h₁ : ∀ v ∈ S, u.fits (p v) :=
    fun _ hv => hu _ (mem_union_left _ (mem_image_of_mem _ hv))
  have h₂ : ∀ i ∈ F, R67.OnGrid u.den (g.cost i) :=
    fun _ hi => (hu _ (mem_union_right _ (mem_image_of_mem _ hi))).1
  let c := tree g F S p p r g.cost u
  have hs : c.Sound :=
    ⟨g.face_nested _ _,no_loss h.forest h.links h.stable hr.1 hp,hr.1,
      fun i _ => g.not_face F r i,fun _ hv => ⟨hp _,le_rfl,h.order _ hv _ hr.1 (hr.2 _ hv)⟩,
      fun _ _ => g.nn _,h₁,h₁,h₂⟩
  have hi : c.support = S := filter_true_of_mem (fun _ hv => h.positive _ hv)
  exact ⟨c,⟨rfl,hp,h.sub,h.forest,h.links,rfl,fun _ _ => le_rfl,hs⟩,rfl,hi,rfl,rfl,rfl,rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem zero_loss (h : c.Sound) : c.noLoss c.w :=
  ⟨∅,h.original,fun _ hi => ⟨h.cost _ hi,le_rfl⟩,empty_subset _,Cut.no_gain ..,
    fun _ _ _ => rfl⟩

variable [Fintype E]

def card (g : Net V E D) (N : Finset E) (p : V → ℚ)
    (A₀ : Flow V Y₀) (f : Preference V) (F : Finset E) (S B : Finset V) :=
  NetCost.offer g N p A₀ S B (g.bill F + peak p S)
    (∑ v ∈ f.afterTwo S, p v)

def Good (g : Net V E D) (N : Finset E) (p : V → ℚ)
    (A₀ : Flow V Y₀) (f : Preference V) (r : Offer V Y₀) :=
  ∃ F S B, Sound g N p f F S B ∧ r = card g N p A₀ f F S B

theorem Good.nonneg (hp : ∀ v, 0 ≤ p v) {u : Offer V Y₀}
    (h : Good g N p A₀ f u) (z : Y₀) : 0 ≤ u.gain z := by
  obtain ⟨F,S,B,hs,rfl⟩ := h
  exact NetCost.available hp hs.pending _ _ _ _

theorem trivial_card (hp : ∀ v, 0 ≤ p v) (hs : S.card ≤ 1)
    (g : Net V E D) (N F : Finset E) (B : Finset V) (A₀ : Flow V Y₀) (f : Preference V) :
    (card g N p A₀ f F S B).amount ≤ 0 ∧ 0 ≤ (card g N p A₀ f F S B).tail :=
  ⟨sub_nonpos.mpr ((peak_one _ (Subset.refl _) hs).trans (le_add_of_nonneg_left (g.bill_nn _))),
    sum_nonneg fun _ _ => hp _⟩

end Body

end
end R65.Stop
