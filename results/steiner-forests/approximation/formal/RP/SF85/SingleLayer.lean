import RP.SF85.LayerStep
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open Parcel

variable {lamp : Gauge} {h : g.Posts K A} {β β₀ : ℚ}

variable {γ : ℚ} {levels L₁ L₂ : Finset ℚ} {Q₀ : Rack V E} {X₀ : Finset V} {root : Finset E}
    {mapQ : ℚ → V → V → ℚ} {pr : V × V → ℚ} {T₀ : ℚ} {A₁ : Finset D} 


namespace Tower
variable (P₀ : g.Tower f y₀ b₀ u₀ Z levels lamp γ β mapQ)
include P₀
variable (i₁ : g.LadderInput f y₀ b₀ Z levels lamp root X₀ R₀ Q₀ n)
include i₁

theorem once [Nonempty V] (ht : t ∈ levels)
    (hp : g.CappedAt root X₀ Q₀ (atLeast levels t) (mapQ (before levels t))
      (2*lamp.error*before levels t) d) :
    g.CappedAt root X₀ Q₀ (aboveAt levels t) (mapQ t)
      (2*lamp.error*t) (d+increment g Q₀ Z y₀ b₀ u₀ t) := by
  intro A hA heads
  let X := A ∪ heads.ends ∪ (Q₀ t).marks
  have hX : postsAt X₀ (atLeast levels t) Q₀ ⊆ X := add_marks ht hA heads.ends
  have hstack := Fabric.stack i₁.built
  have hu := (hstack.control (atLeast levels t) (filter_subset _ _)).more hX
  obtain ⟨hg,hd,he,hs⟩ := smaller_prev ht hstack hA
  obtain ⟨k,hk,S,hS,h₁⟩ := P₀.moves _ ht
  obtain ⟨st⟩ := g.posts_exist hu.forest hu.seen
  have h₂ := P₀.screen i₁.density i₁.localTime ht i₁.spread hg
  have h₃ := h₂.turn heads st hu.forest he hd (subset_union_right.trans subset_union_left)
    subset_union_right hs (i₁.group ht) (i₁.links ht h₂.positive.le)
    hk hS (fun _ hi => P₀.paid _ (bin_iff.mp hi).1) h₁
  have hc := hp X hX st
  have hsize := P₀.telescope ht (i₁.stage_size ht hA heads)
  unfold increment
  linarith only [h₃,hc,hsize]

omit i₁ in
theorem base_layer :
    g.Guard (raw root levels Q₀) (postsAt X₀ levels Q₀) lamp.D R₀ →
    g.CappedAt root X₀ Q₀ levels (mapQ 0) 0 (R85.p*g.bill (raw root levels Q₀)) := by
  intro hg A _ st
  rw [zero_mul,add_zero]
  exact st.first_price hg.forest P₀.zero

theorem down [Nonempty V] (hs : L₁ ⊆ levels)
    (hd : ∀ x ∈ L₁,∀ y ∈ levels,y < x → y ∈ L₁) :
    g.CappedAt root X₀ Q₀ (levels \ L₁) (mapQ (peak id L₁))
      (2*lamp.error*peak id L₁)
      (R85.p*g.bill (raw root levels Q₀)+∑ t ∈ L₁,increment g Q₀ Z y₀ b₀ u₀ t) := by
  induction L₁ using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · subst S
      rw [sdiff_empty,sum_empty,add_zero,show peak id (∅ : Finset ℚ)=0 by simp [peak],mul_zero]
      exact P₀.base_layer ((Fabric.stack i₁.built).control _ (Subset.refl _))
    let t := S.max' hn
    have ht : t ∈ S := max'_mem _ _
    have hsub := hs ht
    have hst : peak id S=t := by
      apply le_antisymm
      · exact peak_le (P₀.scale.active _ hsub).le (fun _ h => S.le_max' _ h)
      exact le_peak id ht
    have he : S.erase t=levelsBelow levels t := by
      ext u
      rw [mem_erase,levelsBelow,mem_filter]
      exact ⟨fun h => ⟨hs h.2,lt_of_le_of_ne (S.le_max' _ h.2) h.1⟩,
        fun h => ⟨h.2.ne,hd t ht u h.1 h.2⟩⟩
    have h1 : levels \ levelsBelow levels t = atLeast levels t := by
      ext x;simp only [levelsBelow,atLeast,mem_filter,mem_sdiff];grind
    have h2 : levels \ S = aboveAt levels t := by
      ext u
      rw [mem_sdiff,aboveAt,mem_filter]
      exact ⟨fun h => ⟨h.1,lt_of_not_ge (fun hl => h.2
        (hl.eq_or_lt.elim (fun he => he.symm ▸ ht) (hd _ ht _ h.1)))⟩,
        fun h => ⟨h.1,fun hu => h.2.not_ge (S.le_max' _ hu)⟩⟩
    have hv := ih (levelsBelow levels t) (he ▸ erase_ssubset ht) (filter_subset _ _)
      (fun a ha b hb hh => mem_filter.mpr ⟨hb,hh.trans (mem_filter.mp ha).2⟩)
    rw [h1] at hv
    rw [h2,hst,←sum_erase_add _ _ ht,he,←add_assoc]
    exact P₀.once i₁ hsub hv

end Tower

end
end R85.Net

