import RP.SF165.Stop.Corridor

/-! The loss of real winners under the same old virtual links is
controlled by two nested occupied sets. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

theorem cover_rank (h : ∀ v ∈ A, ∃ y ∈ B, g.walk H v y) :
    g.spread H A ≤ g.spread H B := by
  apply card_le_card
  intro U hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,hw⟩ := h _ hv
  exact mem_image.mpr ⟨y,hy,(g.block_eq.mpr hw).symm⟩

theorem amount_extra (h : ∀ v ∈ A, ∃ y ∈ B ∪ X, g.walk H v y) :
    g.spread H A ≤ g.spread H B + X.card := by
  refine le_trans (cover_rank h) ?_
  rw [spread,image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)

theorem rank_gap (hh : H ⊆ T) (hs : A ⊆ B) :
    g.spread H A + g.spread T B ≤ g.spread T A + g.spread H B := by
  have step (U : Finset V) :
      g.spread H A + g.spread T (U ∪ A) ≤ g.spread T A + g.spread H (U ∪ A) := by
    induction U using Finset.induction_on with
    | empty => simp [Nat.add_comm]
    | @insert v U _ ih =>
      rw [insert_union]
      simp only [spread,image_insert] at ih ⊢
      by_cases hv : g.block H v ∈ (U ∪ A).image (g.block H)
      · have ht : g.block T v ∈ (U ∪ A).image (g.block T) := by
          obtain ⟨x,hx,he⟩ := mem_image.mp hv
          exact mem_image.mpr ⟨x,hx,g.block_eq.mpr (g.lift_walk (g.block_eq.mp he) hh)⟩
        rw [insert_eq_of_mem hv,insert_eq_of_mem ht]
        exact ih
      rw [card_insert_of_notMem hv]
      have he := card_insert_le (g.block T v) ((U ∪ A).image (g.block T))
      omega
  simpa only [union_eq_left.mpr hs] using step B

theorem same_ports (hp : ∀ v, 0 ≤ p v) (hf : F ⊆ H) (K : Finset E) (m : Mesh) (n : ℕ) :
    g.spread H (ports g F K p m n) = g.spread H (liveAt p m n) := by
  apply le_antisymm
  · apply cover_rank
    intro v hv
    have h₁ := (lt_min_iff.mp (mem_filter.mp hv).2).1
    obtain ⟨y,hy,he⟩ := peak_owner hp (g.nonempty_part (g.mem_parts F v))
    exact ⟨y,now.mpr (h₁.trans_eq he.symm),g.lift_walk (g.walk_symm (g.in_block.mp hy)) hf⟩
  exact card_le_card (image_mono _ (live_ports ..))

/-- B₀ counts local vacancies other than those explained solely by
the grantor. Λ is the exceptional set on the full comparison. -/
theorem charge_rank {B₀ Λ : ℕ}
    (hf : g.forest (F ∪ K)) (hd : Disjoint F K) (hr : R ⊆ F)
    (hs : A ⊆ S)
    (hcost : B₀ + g.spread R S ≤ g.spread R B)
    (ha : g.spread F B = g.spread F A)
    (hb : g.spread (F ∪ K) B = g.spread (F ∪ K) A)
    (hΛ : g.spread (R ∪ K) B ≤ g.spread (R ∪ K) S + Λ) :
    B₀ + g.spread R A + g.spread (F ∪ K) A ≤
      g.spread (R ∪ K) A + g.spread F A + Λ := by
  have h₁ := Rank.promote hf hd hr B
  have h₂ := rank_gap (g:=g) (H:=R) (T:=R ∪ K) subset_union_left hs
  omega

end Layer

end
end R65.Stop
