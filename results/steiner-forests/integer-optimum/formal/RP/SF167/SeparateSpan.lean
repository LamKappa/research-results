import RP.SF167.TwinFree
import RP.SF167.Reserve

namespace R67.Binary
open Finset Submodule
open scoped Classical
noncomputable section
variable {M E : Type} [AddCommGroup M] [Module Bit M]
    [DecidableEq E] {v : E → M} {A G : Finset E}

theorem split_nonzero {x : M} (hx : x ∈ rows v A) (hn : x ≠ 0) :
    ∃ (i : E) (B : Finset E), i ∈ A ∧ B ⊆ A ∧ x-v i ∈ rows v B ∧ v i ∉ rows v B := by
  let S := A.powerset.filter fun T => x ∈ rows v T
  obtain ⟨T,ht,hmin⟩ := S.exists_min_image Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset_self _,hx⟩⟩
  obtain ⟨hs,he⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hs
  obtain hh | ⟨i,hi⟩ := T.eq_empty_or_nonempty
  · rw [hh,rows_empty,Submodule.mem_bot] at he; exact (hn he).elim
  have h₀ : x ∉ rows v (T.erase i) := by
    intro h
    exact (card_erase_lt_of_mem hi).not_ge (hmin _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),h⟩))
  have eq : rows v T = one (v i) ⊔ rows v (T.erase i) := by
    rw [←rows_insert,insert_erase hi]
  rw [eq] at he
  refine ⟨i,T.erase i,hsub hi,(erase_subset _ _).trans hsub,?_,?_⟩
  · obtain ⟨a,ha,b,hb,h⟩ := Submodule.mem_sup.mp he
    rcases unique_span ha with h₁|h₁
    · rw [h₁,zero_add] at h
      exact (h₀ (h ▸ hb)).elim
    rw [← h,h₁,add_sub_cancel_left]
    exact hb
  intro h
  rw [sup_eq_right.mpr (one_le.mpr h)] at he
  exact h₀ he

theorem independent_span
    (h : ∀ i ∈ A, ∀ B ⊆ A ∪ G, v i ∈ rows v B → ∃ j ∈ B,v j=v i)
    (hne : ∀ i ∈ A, ∀ j ∈ G, v i ≠ v j)
    {x : M} (hx : x ∈ rows v A) (hg : x ∈ rows v G) : x=0 := by
  by_contra hn
  obtain ⟨i,B,hi,hb,hu,he⟩ := split_nonzero hx hn
  have hv : v i ∈ rows v (B ∪ G) := by
    have hm := (rows v (B ∪ G)).sub_mem
      (rows_mono v subset_union_right hg) (rows_mono v subset_union_left hu)
    rwa [sub_sub_cancel] at hm
  obtain ⟨j,hj,h₀⟩ := h _ hi _ (union_subset_union hb (Subset.refl G)) hv
  rcases mem_union.mp hj with h₁|h₁
  · exact he (h₀ ▸ row_mem _ h₁)
  exact hne _ hi _ h₁ h₀.symm

variable {V D : Type} [Fintype D] {g : Net V E D}
    {P F : Finset E} {s : E → Mask D} {r : E} {a : D}

theorem faithful_quotient (hm : g.Minimal P F) (hr : g.Routing P F s)
    (ht : r ∈ F) (ha : s r a ≠ 0)
    (hi : ∀ i ∈ A ∪ G,axis F s r a i)
    (hne : ∀ i ∈ A, ∀ j ∈ G,s i ≠ s j) :
    faithful (rows s G).mkQ (one (s r) ⊔ rows s A) := by
  intro x hx he
  rw [mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨u,hu,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  have hv : u=0 := by
    have hg : (u+y) a = 0 :=
      annihilate (v:=s) (fun i h => (hi i (mem_union_right A h)).2.2.1) he
    have hy' : y a = 0 :=
      annihilate (v:=s) (fun i h => (hi i (mem_union_left G h)).2.2.1) hy
    rw [Pi.add_apply,hy',add_zero] at hg
    rcases unique_span hu with h|h
    · exact h
    exact (ha (h ▸ hg)).elim
  rw [hv,zero_add] at he ⊢
  exact independent_span (fun i h _ hB => no_dependence hm hr ht ha
      (hi _ (mem_union_left _ h)) (fun j hj => hi j (hB hj)))
    hne hy he

end
end R67.Binary
