import DD.Menu.Build
/-! One bounded bundle per connected component that meets the current
unmarked set. The cost sum is over disjoint physical edge IDs. -/
namespace DD.Menu
open KSum Physical Normalize Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {c : E → ℝ} {U M : Finset V}
    {L : List (Finset E)} {F : Finset E}

/-- Map every physically feasible acquisition to a member of the bounded
menu for the same missing set. The mapped paths may overlap. -/
theorem cover_all (h : Covers G c L) (nn : ∀ i, 0 ≤ c i)
    (p : ∀ u ∈ U, ∃ z ∈ M, Reach G F u z) :
    ∃ B ∈ choices L (2*U.card), bill c B ≤ bill c F ∧
      ∀ u ∈ U, ∃ z ∈ M, Reach G B u z := by
  classical
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    by_cases ne : U.Nonempty
    · obtain ⟨u,hu⟩ := ne
      obtain ⟨v,hv,a⟩ := p u hu
      let S := U.filter (fun z => Reach G F v z)
      have sj : S ⊆ U := filter_subset _ _
      have ns : S.Nonempty := ⟨u,mem_filter.mpr ⟨hu,reversePath a⟩⟩
      let A := side G F v
      have root (i : V) (hi : i ∈ insert v S) : Reach G A v i := by
        rcases mem_insert.mp hi with rfl|hi
        · exact .refl
        exact (reach_side_iff G).mpr (mem_filter.mp hi).2
      have span : spans G A (insert v S) :=
        fun i hi j hj => (reversePath (root i hi)).trans (root j hj)
      obtain ⟨B,mb,cb,b⟩ := bundle h nn ns span
      have rest : ∀ u ∈ U \ S, ∃ z ∈ M, Reach G (F \ A) u z := by
        intro i hi
        obtain ⟨m,n⟩ := mem_sdiff.mp hi
        obtain ⟨z,hz,q⟩ := p i m
        have se : ¬Reach G F v i := fun e => n (mem_filter.mpr ⟨m,e⟩)
        exact ⟨z,hz,(reach_other_side_iff G se).mpr q⟩
      obtain ⟨C,mc,cc,q⟩ := ih _ (sdiff_ssubset sj ns) rest
      refine ⟨B ∪ C,promote (union mb mc) ?_,?_,?_⟩
      · have eq := card_sdiff_add_card_eq_card sj
        omega
      · have eq : bill c (F \ A) + bill c A = bill c F :=
          sum_sdiff (side_subset G F v)
        linarith [bill_union_le c B C nn]
      · intro i mi
        by_cases m : i ∈ S
        · exact ⟨v,hv,reach_mono G subset_union_left (b i m)⟩
        obtain ⟨z,hz,t⟩ := q i (mem_sdiff.mpr ⟨mi,m⟩)
        exact ⟨z,hz,reach_mono G subset_union_right t⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,by simpa using (zero (L:=L)), by simpa [bill] using bill_nn nn F,by simp⟩

def menu (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E) : List (Finset E) :=
  (vs.product vs).filterMap (fun s =>
    (Distance.shortest G es w s.1 s.2).map fun row => row.2.toFinset)

theorem menu_covers {vs : List V} {es : List E} (ve : ∀ v, v ∈ vs) (ee : ∀ e, e ∈ es)
    {w : E → ℚ} (hw : ∀ e, 0 ≤ w e) :
    Covers G (fun e => (w e : ℝ)) (menu G w vs es) := by
  intro u v a r
  obtain ⟨F,fr,le⟩ := r
  obtain ⟨p,hp,cost⟩ := Distance.shortest_complete hw ee fr
  obtain ⟨reach,bill_le⟩ := Distance.shortest_sound hw hp
  refine ⟨p.2.toFinset,?_,reach,bill_le.trans (cost.trans le)⟩
  refine List.mem_filterMap.mpr ⟨(u,v),List.mem_product.mpr ⟨ve _,ve _⟩,?_⟩
  simp [hp]
end DD.Menu
