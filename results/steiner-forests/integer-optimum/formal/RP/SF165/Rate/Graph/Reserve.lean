import RP.SF165.Rate.Graph.Align
import RP.SF165.Rate.Graph.Marks
import RP.SF167.Reserve

namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M}
  {h g e i : E} {W : Submodule Bit M} {l : M →ₗ[Bit] Bit}

structure Protected (v : E → M) (h : E) (W : Submodule Bit M) : Prop where
  root : v h ∈ W
  formed : W ≤ rows v ((rim v h).filter fun i => v i ∈ W)

theorem Protected.le (hw : Protected v h W) : W ≤ whole v h :=
  hw.formed.trans (rows_mono v (filter_subset ..))

def dark (v : E → M) (h : E) (W : Submodule Bit M) (l : M →ₗ[Bit] Bit) :=
  (rim v h).filter (fun i => v i ∉ W ∧ l (v i)=0)

def reserved (v : E → M) (h : E) (W : Submodule Bit M) (l : M →ₗ[Bit] Bit) :=
  rows v (dark v h W l)

theorem reserve_le (v : E → M) (h : E) (W : Submodule Bit M) (l : M →ₗ[Bit] Bit) :
    reserved v h W l ≤ whole v h := rows_mono v (filter_subset ..)

theorem wall_clear (c : Code G v) (hw : Protected v h W) (hl : Aligned v h l)
    (hi : i ∈ dark v h W l) :
    ∃ f : M →ₗ[Bit] Bit, f (v i) = 1 ∧ W ≤ f.ker ∧
      ∀ j ∈ dark v h W l,j ≠ i → f (v j)=0 := by
  obtain ⟨hr,hn,h₀⟩ := mem_filter.mp hi
  have hb := (mem_rim.mp hr).resolve_left (fun he => hn (he.symm ▸ hw.root))
  obtain ⟨S,hs,hm⟩ := c.wall_iff.mp hb
  obtain ⟨j,_,he,hij⟩ := c.wall_partner hs hm
  obtain ⟨f,hf⟩ := c.detect hs
  have hj : v j ∉ W := (Zone.partners hw.root hij).not.mp hn
  have hu : l (v j)=1 := by
    have ht := congrArg l hij
    rw [map_add,h₀,zero_add,hl.1] at ht
    exact ht
  refine ⟨f,(hf _ hr).trans (ite_eq_left hm),hw.formed.trans (rows_le.mpr ?_),?_⟩
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
    rw [LinearMap.mem_ker,hf _ hx₁,flag,he,ite_eq_right]
    intro hm
    rcases mem_insert.mp hm with h'|h'
    · exact hn (h' ▸ hx₂)
    exact hj (mem_singleton.mp h' ▸ hx₂)
  intro x hx hne
  obtain ⟨hx₁,_,hx₂⟩ := mem_filter.mp hx
  rw [hf _ hx₁,flag,he,ite_eq_right]
  intro hm
  have hh := mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
  subst x
  exact one_ne_zero (hu.symm.trans hx₂)

theorem clear_base (c : Code G v) (hw : Protected v h W) (hl : Aligned v h l) :
    faithful (reserved v h W l).mkQ W := by
  intro x hx hz
  rw [mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨A,ha,he⟩ := small_support hz
  rcases A.eq_empty_or_nonempty with he'|⟨i,hi⟩
  · rw [he',sum_empty] at he
    exact he.symm
  obtain ⟨f,h₀,h₁,h₂⟩ := wall_clear c hw hl (ha hi)
  have ht : f x=0 := h₁ hx
  rw [← he,map_sum,sum_eq_single i (fun j hj hn => h₂ _ (ha hj) hn)
    (fun hn => (hn hi).elim),h₀] at ht
  exact (one_ne_zero ht).elim

theorem clear_extended [FiniteDimensional Bit M] (c : Code G v) (hw : Protected v h W)
    (hl : Aligned v h l) {A : Finset E} (hi : Indep (whole v h) v A) :
    faithful (reserved v h W l).mkQ (rows v A ⊔ W) := by
  have ht := dim_quot (whole v h) (rows v A)
  have he : dim ((rows v A).map (whole v h).mkQ) = dim (rows v A) := by
    unfold Indep at hi
    have hu := dim_rows_le v A
    have hv := Submodule.finrank_map_le (whole v h).mkQ (rows v A)
    unfold dim at *
    omega
  intro x hx hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hx
  have hm : a+b ∈ whole v h :=
    reserve_le v h W l (by rwa [mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz)
  have hu : a ∈ whole v h := by
    have h' := (whole v h).sub_mem hm (hw.le hb)
    rwa [add_sub_cancel_right] at h'
  have hz₁ := dim_injective he a ha (by rwa [mkQ_apply,Submodule.Quotient.mk_eq_zero])
  rw [hz₁,zero_add] at hz ⊢
  exact clear_base c hw hl _ hb hz

end
end R65.Rate.Graph
