import RP.SF167.ForestEuler
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}


theorem leaf_vertex (hf : g.forest F) (hs : g.vertices F ⊆ A) (ha : A.Nonempty) :
    ∃ x ∈ A, (g.incidenceAt F x).card ≤ 1 := by
  by_contra! hn
  have h1 := sum_le_sum (s:=A)
    (f:=fun _ => (2:ℕ)) (g:=fun x => (g.incidenceAt F x).card)
    (fun _ hx => hn _ hx)
  have h2 (e) (he : e ∈ F) : g.incidenceCount A e = 2 := by
    obtain ⟨h₁,h₂⟩ := g.vertices_pair he
    simp [incidenceCount,hs h₁,hs h₂]
  rw [g.incidence_sum_ends hf,sum_congr rfl h2] at h1
  rw [sum_const,sum_const] at h1
  have h3 : F.card < A.card := by
    rcases F.eq_empty_or_nonempty with he|h
    · rw [he,card_empty];exact card_pos.mpr ha
    exact g.proper_forest hf h hs
  simp only [smul_eq_mul] at h1
  omega

theorem constant_rent (hf : g.forest F) (hd : ∀ x, 0 ≤ d x)
    (he : ∀ x y, g.walk F x y → d x=d y) :
    (∑ x, d x) = g.rent F d + ∑ e ∈ F, d (g.ends e).1 := by
  have h0 : (∑ U ∈ g.parts F, ∑ e ∈ g.partEdges F F U, d (g.ends e).1) =
      ∑ e ∈ F, d (g.ends e).1 :=
    sum_fiberwise_of_maps_to (g:=fun e => g.block F (g.ends e).1)
      (fun _ _ => g.mem_parts _ _) (fun e => d (g.ends e).1)
  rw [← g.sum_all_parts F d,rent,← h0,← sum_add_distrib]
  apply sum_congr rfl
  intro U hu
  obtain ⟨a,ha,hv⟩ := peak_owner hd (g.nonempty_part hu)
  have h1 (x) (hx : x ∈ U) : d x = peak d U :=
    (he x a (g.same_part hu hx ha)).trans hv
  have h2 (i) (hi : i ∈ g.partEdges F F U) : d (g.ends i).1=peak d U :=
    h1 _ (g.owners (Subset.refl _) hi).1
  rw [sum_congr rfl h1,sum_congr rfl h2,sum_const,sum_const,← g.directed_count hf hu ha,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

def blockPeak (F : Finset E) (p : V → ℚ) (x : V) := peak p (g.block F x)

theorem blockPeak_rent (F : Finset E) (p : V → ℚ) :
    g.rent F (g.blockPeak F p) = g.rent F p := by
  apply sum_congr rfl
  intro U hu
  have he (x) (hx : x ∈ U) : g.blockPeak F p x = peak p U := by
    rw [blockPeak,← (g.eq_of_in_part hu x).mp hx]
  apply le_antisymm
  · exact peak_le (peak_nn _ _) (fun _ h => (he _ h).le)
  obtain ⟨v,hv⟩ := g.nonempty_part hu
  exact (he v hv).symm.trans_le (le_peak _ hv)

theorem rent_dom (h : ∀ x, p x ≤ d x) (F : Finset E) : g.rent F p ≤ g.rent F d := by
  apply sum_le_sum
  intro U _
  exact peak_le (peak_nn _ _) (fun _ hx => (h _).trans (le_peak _ hx))


end
end R67.Net
