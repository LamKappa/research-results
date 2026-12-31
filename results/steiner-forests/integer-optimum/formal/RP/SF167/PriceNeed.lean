import RP.SF167.Printed
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
   {rise : ℚ → ℚ} {r₀ : ℕ}

variable {ids : Finset ι} {J₁ J₂ : Finset ι} {f : ι → Pouch D}
    {bands black : Finset ℚ} {C₀ T₀ : ℚ} {A₁ : Finset D} {ν : ι → E → ℚ}

variable {g} [DecidableEq D] {x₀ : Net.Source g f A₁ ids y M₀ T₀}

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


variable {k n Ω : ℕ} {pr : V × V → ℚ} {u₀ : ι → ℚ} {v₀ : Finset ι → ℚ}
  {l₀ : Finset ι → (V × V → ℚ) → Prop}
open RootBand

def rowOK (g : Net V E D) (f : ι → Pouch D) (A : Finset D) (ids : Finset ι) (u₀ : ι → ℚ)
    (l₀ : Finset ι → (V × V → ℚ) → Prop) (m k : ℕ) (v₀ : Finset ι → ℚ) :=
  ∃ K ⊆ ids,K.card ≤ m ∧ ∀ L,ids \ K ⊆ L → Disjoint K L →
    ∀ pr,l₀ L pr → ∃ I ⊆ ids,g.Job pr (A ∪ Pouch.collected f K) k (v₀ I + ∑ i ∈ K,u₀ i)

omit [DecidableEq D] in
theorem free_tree (h : g.onNames A₁ H) (hc : g.bill H=0)
    (hn : A₁.card ≤ k)
    (ht : ∀ v : V × V,g.walk univ v.1 v.2 → pr v ≤ Parcel.direct g v.1 v.2) :
    g.Job pr A₁ k 0 := by
  refine ⟨A₁.image g.ask,⟨?_,card_image_le.trans hn,?_⟩,?_⟩
  · intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact g.lift_walk (h d hd) (subset_univ _)
  · apply sum_nonpos
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact (ht _ (g.lift_walk (h d hd) (subset_univ _))).trans
      (Parcel.direct_le ⟨_,h d hd,by rw [hc,mul_zero]⟩)
  intro d hd
  exact g.jobGraph.walk_edge (mem_image_of_mem g.ask hd)

theorem row [Nonempty V] (w : TrimRule D₀ M₀ γ R n N₀ Ω k)
    (ha : A₁.card ≤ n) (he : a₀.Earns u₀ v₀)
    (hdesk : ∀ L pr,l₀ L pr → Printed g f y u₀ L pr D₀ M₀ γ R n N₀ Ω k) :
    rowOK g f A₁ ids u₀ l₀ (Ω^N₀) k v₀ := by
  rcases a₀.T_pos.eq_or_lt with hT|hT
  · refine ⟨∅,empty_subset _,Nat.zero_le _,fun L _ _ pr hp => ⟨∅,empty_subset _,?_⟩⟩
    simp [Pouch.collected]
    have h1 := a₀.on ∅ (empty_subset _)
    simp [Pouch.collected] at h1
    have h2 := (a₀.cost ∅ (empty_subset _)).trans_eq hT.symm
    have h3 := free_tree h1 (le_antisymm h2 (g.bill_nn _)) (ha.trans w.task) (hdesk _ _ hp).price
    have h4 := he ∅ (empty_subset _) ∅
    simp only [inter_empty,g.bill_empty,mul_zero,sum_empty,sub_zero,←hT,add_zero,observed,
      sum_const_zero] at h4
    exact h3.relax (Subset.refl _) le_rfl h4
  obtain ⟨K,S,u,h⟩ := large_group hT w.steps w.limits.age a₀.positive a₀.sum
  refine ⟨K,h.bound,h.large,?_⟩
  intro L hL _ pr hp
  have hsL : S ⊆ L := fun _ hi => hL (mem_sdiff.mpr ⟨h.sub hi,disjoint_right.mp h.separated hi⟩)
  obtain ⟨Z,hZ,hmiss,b₀,levels,hs,hp'⟩ := (hdesk _ _ hp).cut _ hsL u h.start h.rest
  obtain ⟨ha',hX⟩ := root_size ha h (a₀.sum_arms h.bound) g f
  have hz := hZ.trans h.sub
  have hbudget := w.budget h.start hX hT.le
  have hfree := h.trim a₀.positive
    (hmiss.trans (mul_le_mul_of_nonneg_left (a₀.sum_le h.sub) prec_pos.le))
  have hΩ : 0 < (Ω:ℚ) := by exact_mod_cast (show 0 < Ω from w.steps)
  obtain ⟨I,hi,F,q',hg,hq⟩ := a₀.real_offer w.limits hs hz h.bound
    (h.separated.mono_right hZ) (mul_pos w.reach (div_pos h.start hΩ)) hbudget hfree he
  exact ⟨K ∪ I,union_subset h.bound (hi.trans hz),
    (hp' _ ha' _ (a₀.sum_le hz) hX _ hi _ _ hg).relax (Subset.refl _) le_rfl hq⟩

end Source

end
end R67.Net
