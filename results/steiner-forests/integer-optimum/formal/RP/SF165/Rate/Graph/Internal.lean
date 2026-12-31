import RP.SF165.Rate.Graph.Roles
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E}

omit [Fintype E] [DecidableEq E] in
theorem binary_sum (v : E → M) (A : Finset E) (d : E → Bit) :
    ∑ i ∈ A.filter (fun i => d i ≠ 0), v i = ∑ i ∈ A,d i • v i := by
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rcases bit_cases (d i) with h|h <;> simp [h]

omit [Fintype E] [DecidableEq E] in
theorem small_support {x : M} {A : Finset E} (hv : x ∈ rows v A) :
    ∃ B ⊆ A, ∑ i ∈ B,v i = x := by
  obtain ⟨d,hd⟩ := mem_rows_iff.mp hv
  exact ⟨_,filter_subset _ _,(binary_sum _ _ _).trans hd⟩

namespace Zone
variable {Z : Zone G h} {S : Finset V} {A : Finset E}

def far (Z : Zone G h) (v : E → M) := rows v (univ \ Z.inside)

theorem whole_le (Z : Zone G h) (c : Code G v) : whole v h ≤ Z.far v :=
  rows_mono _ (fun _ hi => mem_sdiff.mpr ⟨mem_univ _,fun hn => inside_not c hn hi⟩)

theorem inner_cut (c : Code G v) (ha : A ⊆ Z.inside) (hx : ∑ i ∈ A,v i ∈ Z.far v) :
    ∃ S ⊆ Z.nodes, Z.along S = A := by
  obtain ⟨B,hb,he⟩ := small_support hx
  have hd : Disjoint A B :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hb hj)).2 (ha hi)
  have h₀ : ∑ i ∈ A ∪ B,v i = 0 := by rw [sum_union hd,he,bits_add]
  obtain ⟨T,_,ht⟩ := c.cuts h₀
  refine ⟨Z.nodes ∩ T,inter_subset_left,?_⟩
  rw [Z.along_restrict,along,ht]
  ext i
  simp only [mem_inter,mem_union]
  exact ⟨fun h => h.2.resolve_right (fun hn => (mem_sdiff.mp (hb hn)).2 h.1),
    fun h => ⟨ha h,.inl h⟩⟩

theorem local_span (Z : Zone G h) (c : Code G v) (S : Finset V) :
    ∑ i ∈ Z.along S,v i ∈ whole v h := by
  have he := accounts c (inter_subset_left : Z.nodes ∩ S ⊆ Z.nodes)
  rw [Z.along_restrict] at he
  rw [he]
  exact add_mem (sum_mem fun i hi => row_mem v (port_rim c (mem_attached.mp hi).1))
    (sum_mem fun i hi => row_mem v (port_rim c (mem_attached.mp hi).1))

theorem far_iff (c : Code G v) (he : e ∈ Z.inside) :
    v e ∈ Z.far v ↔ v e ∈ whole v h := by
  refine ⟨fun hx => ?_,fun hx => Z.whole_le c hx⟩
  have ha : ∑ i ∈ ({e} : Finset E),v i ∈ Z.far v := by rw [sum_singleton];exact hx
  obtain ⟨T,_,ht⟩ := inner_cut c (singleton_subset_iff.mpr he) ha
  have h₁ := Z.local_span c T
  rwa [ht,sum_singleton] at h₁

theorem bridge_iff (c : Code G v) (he : e ∈ Z.inside) :
    v e ∈ whole v h ↔ ∃ S ⊆ Z.nodes,Z.along S = {e} := by
  refine ⟨fun hx => inner_cut c (singleton_subset_iff.mpr he) ?_,?_⟩
  · rw [sum_singleton]
    exact Z.whole_le c hx
  rintro ⟨S,_,hi⟩
  have hu := Z.local_span c S
  rwa [hi,sum_singleton] at hu

theorem singleton_free (c : Code G v) (hs : (Z.along S).Nonempty)
    (hu : ∀ i ∈ Z.along S,v i ∉ whole v h) : 2 ≤ (Z.along S).card := by
  have ha := card_pos.mpr hs
  by_contra! hn
  obtain ⟨i,he⟩ := card_eq_one.mp (show (Z.along S).card=1 by omega)
  have ht := Z.local_span c S
  rw [he,sum_singleton] at ht
  exact hu i (by rw [he];simp) ht

end Zone
end
end R65.Rate.Graph
