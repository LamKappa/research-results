import RP.SF85.SnapMap
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}


/-- Each non-root vertex is the far endpoint of exactly one real edge.
The count is for the original physical IDs, including zero cost edges. -/
theorem directed_count (hf : g.forest F) (hu : U ∈ g.parts F) (ha : a ∈ U) :
    (g.partEdges F F U).card+1=U.card := by
  let T := g.partEdges F F U
  have he (i) (hi : i ∈ T) : g.branch F a i := by
    obtain ⟨him,hx⟩ := mem_filter.mp hi
    exact ⟨him,g.block_eq.mp (hx.trans ((g.eq_of_in_part hu a).mp ha))⟩
  have h1 : T.image (g.tip F a) = U.erase a := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hh := he _ hi
      obtain ⟨_,h₂⟩ := g.entrance hf hh
      have hn : g.tip F a i≠a := fun heq => g.not_face F a i (by rw [heq] at h₂; exact h₂)
      have hw := (g.heel_connected hh).2
      exact mem_erase.mpr ⟨hn,((g.eq_of_in_part hu _).mpr
        (((g.eq_of_in_part hu a).mp ha).trans (g.block_eq.mpr hw).symm))⟩
    intro h
    obtain ⟨hne,hx⟩ := mem_erase.mp h
    have hw := g.same_part hu ha hx
    obtain ⟨i,hi,he⟩ := g.last_tip hf hw hne.symm
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨g.path_sub _ _ _ hi,
      (g.block_eq.mpr (g.path_origin hw hi).2).trans ((g.eq_of_in_part hu _).mp ha).symm⟩,he⟩
  have h2 : Set.InjOn (g.tip F a) (↑T : Set E) :=
    fun _ hi _ hj => g.tip_unique hf (he _ hi) (he _ hj)
  rw [← card_erase_add_one ha,← h1,card_image_of_injOn h2]

theorem sum_marked (Q : Finset E) (B : Finset V) :
    ∑ U ∈ g.parts Q, (B ∩ U).card = B.card := by
  have hh := sum_fiberwise_of_maps_to (s:=B) (t:=g.parts Q) (g:=g.block Q)
    (fun x _ => g.mem_parts Q x) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at hh
  rw [← hh]
  apply sum_congr rfl
  intro U hu
  apply congrArg card
  ext x
  simp only [mem_inter,mem_filter,g.eq_of_in_part hu,eq_comm]

theorem forest_formula (hf : g.forest F) :
    F.card+(g.parts F).card=Fintype.card V := by
  have hh (U) (hu : U ∈ g.parts F) :
      (g.partEdges F F U).card+1=U.card := by
    obtain ⟨a,ha⟩ := g.nonempty_part hu
    exact g.directed_count hf hu ha
  have h1 := sum_congr rfl hh
  have h2 : ∑ U ∈ g.parts F, (g.partEdges F F U).card=F.card := by
    have hw := sum_fiberwise_of_maps_to (s:=F) (t:=g.parts F)
      (g:=fun e => g.block F (g.ends e).1) (fun _ _ => g.mem_parts _ _) (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hw
    exact hw
  have h3 : (∑ U ∈ g.parts F, U.card)=Fintype.card V := by
    simpa using g.sum_marked F univ
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,h2,h3] at h1
  exact h1

theorem proper_forest (hf : g.forest F) (hn : F.Nonempty) (hs : g.vertices F ⊆ A) :
    F.card < A.card := by
  let Z := (univ \ A).image (g.block F)
  have hi : Set.InjOn (g.block F) (↑(univ \ A) : Set V) :=
    fun _ h _ _ he => g.not_touched (g.block_eq.mp he) (fun h' => (mem_sdiff.mp h).2 (hs h'))
  have hz : Z ⊂ g.parts F := by
    refine ⟨image_mono _ sdiff_subset,?_⟩
    intro h
    obtain ⟨i,hi⟩ := hn
    obtain ⟨x,hx,he⟩ := mem_image.mp (h (g.mem_parts F (g.ends i).1))
    have h1 : x ∉ g.vertices F := fun h0 => (mem_sdiff.mp hx).2 (hs h0)
    exact h1 ((g.not_touched (g.block_eq.mp he) h1).symm ▸ (g.vertices_pair hi).1)
  have hc := card_lt_card hz
  unfold Z at hc
  rw [card_image_of_injOn hi,card_sdiff_of_subset (subset_univ _),card_univ] at hc
  have := g.forest_formula hf
  omega


end
end R85.Net

