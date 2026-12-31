import RP.SF167.Cographic
/-! Finite weighted basis selection. At all cutoffs simultaneously, heavier
selected vectors span the heavier input vectors modulo the protected subspace. -/
namespace R67
open Finset Module Submodule
noncomputable section

def above {I : Type} (w : I → ℚ) (A : Finset I) (t : ℚ) :=
  A.filter fun i => t ≤ w i
@[simp] theorem mem_above {I : Type} {w : I → ℚ} {A : Finset I} {t : ℚ} {i : I} :
    i ∈ above w A t ↔ i ∈ A ∧ t ≤ w i := mem_filter

variable {M I : Type} [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
def Indep (U : Submodule Bit M) (v : I → M) (S : Finset I) : Prop :=
  dim (rows v S ⊔ U) = dim U + S.card

theorem dim_rows_sup (U : Submodule Bit M) (v : I → M) (S : Finset I) :
    dim (rows v S ⊔ U) ≤ dim U + S.card :=
  (dim_sup_le _ _).trans (by have := dim_rows_le v S; omega)

omit [FiniteDimensional Bit M] in
theorem rows_all {w : I → ℚ} {A : Finset I} {t : ℚ} (h : ∀ i ∈ A, t ≤ w i) :
    above w A t = A := filter_true_of_mem h

theorem greedy_rank (U : Submodule Bit M) (v : I → M) (w : I → ℚ) (A : Finset I) :
    ∃ S ⊆ A, Indep U v S ∧ rows v A ⊔ U = rows v S ⊔ U ∧
      ∀ t, rows v (above w A t) ⊔ U = rows v (above w S t) ⊔ U := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|hne
    · subst A
      exact ⟨∅,Subset.refl _,by simp [Indep],rfl,fun _ => rfl⟩
    obtain ⟨i,hi,hmin⟩ := A.exists_min_image w hne
    obtain ⟨S,hsub,hind,heq,ht⟩ := ih (A.erase i) (erase_ssubset hi)
    have hs : S ⊆ A := hsub.trans (erase_subset _ _)
    have hin : i ∉ S := fun h => (mem_erase.mp (hsub h)).1 rfl
    have hr : rows v A ⊔ U = one (v i) ⊔ (rows v S ⊔ U) := by
      calc
        _ = rows v (insert i (A.erase i)) ⊔ U := by rw [insert_erase hi]
        _ = _ := by rw [rows_insert,sup_assoc,heq]
    have ha (t : ℚ) (hlt : w i < t) : above w A t = above w (A.erase i) t := by
      ext j
      simp only [mem_above,mem_erase]
      exact ⟨fun h => ⟨⟨fun eq => hlt.not_ge (eq ▸ h.2),h.1⟩,h.2⟩,
        fun h => ⟨h.1.2,h.2⟩⟩
    by_cases hx : v i ∈ rows v S ⊔ U
    · rw [sup_eq_right.mpr (one_le.mpr hx)] at hr
      refine ⟨S,hs,hind,hr,?_⟩
      intro t
      rcases le_or_gt t (w i) with hle|hgt
      · rw [rows_all (fun j hj => hle.trans (hmin j hj)),
            rows_all (fun j hj => hle.trans (hmin j (hs hj)))]
        exact hr
      · rw [ha t hgt,ht]
    · have hs' : insert i S ⊆ A := insert_subset hi hs
      have hr' : rows v A ⊔ U = rows v (insert i S) ⊔ U := by
        rw [rows_insert,sup_assoc,hr]
      refine ⟨insert i S,hs',?_,hr',?_⟩
      · unfold Indep at *
        rw [rows_insert,sup_assoc,dim_inc hx,hind,card_insert_of_notMem hin,Nat.add_assoc]
      · intro t
        rcases le_or_gt t (w i) with hle|hgt
        · rw [rows_all (fun j hj => hle.trans (hmin j hj)),
              rows_all (fun j hj => hle.trans (hmin j (hs' hj)))]
          exact hr'
        · have hs'' : above w (insert i S) t = above w S t := by
            ext j
            simp only [mem_above,mem_insert]
            constructor
            · rintro ⟨rfl|hm,hv⟩
              · exact False.elim (hgt.not_ge hv)
              · exact ⟨hm,hv⟩
            · exact fun h => ⟨Or.inr h.1,h.2⟩
          rw [ha t hgt,hs'',ht]

theorem row_basis (v : I → M) (A : Finset I) :
    ∃ S ⊆ A, S.card = dim (rows v A) ∧ rows v A = rows v S := by
  obtain ⟨S,hs,hi,he,_⟩ := greedy_rank ⊥ v (fun _ => 0) A
  simp only [Indep,sup_bot_eq] at hi he
  have h0 : dim (⊥ : Submodule Bit M) = 0 := by simp [dim]
  rw [h0,zero_add] at hi
  exact ⟨S,hs,by rw [he,hi],he⟩

theorem dim_subadd (v : I → M) (A : Finset I) (U : Submodule Bit M) {X : Submodule Bit M}
    (h : X ≤ rows v A ⊔ U) : dim X ≤ dim U + A.card :=
  (dim_mono h).trans (dim_rows_sup U v A)
end
end R67
