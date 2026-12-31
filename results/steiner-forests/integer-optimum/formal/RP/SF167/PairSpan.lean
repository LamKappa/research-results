import RP.SF167.Fano
namespace R67.Binary
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {M D E : Type} [AddCommGroup M] [Module Bit M]
    [DecidableEq E] {v : E → M} {A G : Finset E} {z : M}

theorem unique_span {x y : M} (h : y ∈ one x) : y = 0 ∨ y = x := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  rcases bit_cases c with h|h <;> simp [h] at hc <;> first | exact .inl hc.symm | exact .inr hc.symm

omit [DecidableEq E] in
theorem singleton (w : E → M) (i : E) : rows w {i} = one (w i) := by
  simp [rows,one]

theorem pull_projection (hz : (rows v G).mkQ z ∈ rows ((rows v G).mkQ ∘ v) A) :
    z ∈ rows v (G ∪ A) := by
  rw [← map_rows] at hz
  obtain ⟨y,hy,heq⟩ := hz
  have he : z-y ∈ rows v G := by
    rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply,map_sub,sub_eq_zero]
    exact heq.symm
  rw [rows_union]
  exact Submodule.mem_sup.mpr ⟨_,he,_,hy,sub_add_cancel ..⟩

theorem minimum_pair (hi : ∀ B ⊂ A,z ∉ rows v B) (ha : z ∈ rows v A)
    {x y : E} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    let G := (A.erase x).erase y
    let Q := (rows v G).mkQ
    let W := one (Q (v x)) ⊔ one (Q (v y))
    Q z ∈ W ∧ Q z ∉ one (Q (v x)) ∧ Q z ∉ one (Q (v y)) := by
  intro G Q W
  have h₀ : A = insert x (insert y G) := by
    unfold G
    rw [insert_erase (mem_erase.mpr ⟨Ne.symm hne,hy⟩),insert_erase hx]
  have hA : Q z ∈ rows (Q ∘ v) A := by rw [←map_rows]; exact ⟨_,ha,rfl⟩
  have hG : rows (Q ∘ v) G = ⊥ := by
    apply le_bot_iff.mp
    apply rows_le.mpr
    intro i hi
    change (rows v G).mkQ (v i) = 0
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact row_mem _ hi
  rw [h₀,rows_insert,rows_insert,hG,sup_bot_eq] at hA
  refine ⟨hA,?_,?_⟩
  · intro h
    have ht : G ∪ {x} = A.erase y := by
      unfold G
      ext j
      simp only [mem_union,mem_singleton,mem_erase]
      by_cases hj : j = x <;> simp [hj,hx,hne]
    apply hi _ (erase_ssubset hy)
    rw [← ht]
    apply pull_projection
    rw [singleton]
    exact h
  · intro h
    have ht : G ∪ {y} = A.erase x := by
      unfold G
      rw [union_singleton,insert_erase (mem_erase.mpr ⟨Ne.symm hne,hy⟩)]
    apply hi _ (erase_ssubset hx)
    rw [← ht]
    apply pull_projection
    rw [singleton]
    exact h

variable [DecidableEq M]

theorem plane_triple {x y z : M} (h : z ∈ one x ⊔ one y)
    (hx : z ∉ one x) (hy : z ∉ one y) :
    let D := ({x,y,z} : Finset M)
    D.card = 3 ∧ 0 ∉ D ∧ rows id D ≤ one x ⊔ one y := by
  intro D
  have hz : z ≠ 0 := fun e => hx (e.symm ▸ Submodule.zero_mem _)
  have hxz : x ≠ z := by intro he; exact hx (he ▸ one_mem x)
  have hyz : y ≠ z := by intro he; exact hy (he ▸ one_mem y)
  have hxy : x ≠ y := by intro he;rw [he,sup_idem] at h;exact hy h
  have h₁ : x ≠ 0 := by intro he;subst x; simp [one] at h;exact hy h
  have h₂ : y ≠ 0 := by intro he;subst y; simp [one] at h;exact hx h
  refine ⟨by simp [D,hxy,hxz,hyz],by simp [D,Ne.symm h₁,Ne.symm h₂,Ne.symm hz],?_⟩
  apply rows_le.mpr
  intro v hv
  simp only [D,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact (show one v ≤ one v ⊔ one y from le_sup_left) (one_mem _)
  · exact (show one v ≤ one x ⊔ one v from le_sup_right) (one_mem _)
  exact h

end
end R67.Binary
