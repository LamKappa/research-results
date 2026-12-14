import ST.Slide
import ST.Bounds

/-! Modelling checks against arbitrary physical edge sets and the uncapped LP. -/
namespace ST
open KSum Physical

section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {T : Finset V} {F : Finset E}

omit [DecidableEq V] in
theorem tree_nontrivial (ht : 2 ≤ T.card) :
    Tree G T F ↔ solution G T 1 F := by
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  rw [Tree,solution,quota_one hn]
  exact ⟨fun a => ⟨a.2.1,a.1,a.2.2.1⟩,fun a => ⟨a.2.1,a.1,a.2.2,by omega⟩⟩

omit [DecidableEq V] in
theorem empty_spans (h : T.card ≤ 1) : spans G ∅ T := by
  intro u hu v hv
  have he := Finset.card_le_one.mp h u hu v hv
  subst v
  exact .refl

omit [DecidableEq V] in
theorem tree_small (h : T.card ≤ 1) : Tree G T F ↔ F = ∅ := by
  refine ⟨fun a => a.2.2.2 h,?_⟩
  rintro rfl
  exact ⟨empty_spans h, by simp [Forest], by simp, fun _ => rfl⟩

theorem returned_vertices (h : T.card ≤ 1) (ok : Tree G T F) :
    vertices G T F = T := by
  rw [(tree_small h).mp ok]
  simp [vertices]

theorem tree_connects (ok : Tree G T F) :
    spans G F (vertices G T F) := by
  have ends (x : V) (hx : x ∈ vertices G T F) : ∃ t ∈ T, Reach G F t x := by
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ⟨x,h,.refl⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ok.2.2.1 i hi
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨t,ht,p⟩ := ok.2.2.1 i hi
    exact ⟨t,ht,p.trans (step hi)⟩
  intro u hu v hv
  obtain ⟨a,ha,pa⟩ := ends u hu
  obtain ⟨b,hb,pb⟩ := ends v hv
  exact ((rev pa).trans (ok.1 a ha b hb)).trans pb

theorem prune_tree (h : spans G F T) : ∃ X ⊆ F, Tree G T X := by
  by_cases ht : T.card ≤ 1
  · exact ⟨∅,Finset.empty_subset _,(tree_small ht).mpr rfl⟩
  have nt := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨A,hA,hs⟩ := prune G T 1 ((quota_one nt).mpr h)
  exact ⟨A,hA,(tree_nontrivial (by omega)).mpr hs⟩

theorem cap_eq (π : V → V) {Q : Finset V} (h : Q ⊆ T) :
    contribution T 1 π Q = parts Q π - 1 := by
  exact min_eq_right (Nat.sub_le_sub_right (Finset.card_le_card (Finset.image_mono π h)) _)

theorem uncap {x : Finset V → ℝ} : rowFeasible G T x ↔ primal G T 1 x := by
  unfold rowFeasible primal demand
  have eq (π : V → V) :
      (∑ Q ∈ columns G T, x Q * (contribution T 1 π Q : ℝ)) =
      ∑ Q ∈ columns G T, x Q * ((parts Q π - 1 : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro Q h
    rw [cap_eq π ((mem_columns G T).mp h).1]
  simp only [eq]

variable [Fintype E] {c : E → ℝ}

theorem same_values : admissible G T c = values G T 1 c := by
  ext z
  simp only [admissible, values, Set.mem_ofPred_eq, uncap]

theorem same_lp : valLP G T c = lp G T 1 c := by
  rw [valLP, same_values, lp]

theorem small_lp (h : T.card ≤ 1) :
    admissible G T c = {0} := by
  have hcol : columns G T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hs,ha,_⟩ := (mem_columns G T).mp hk
    have := Finset.card_le_card hs
    omega
  ext z
  simp only [admissible,Set.mem_ofPred_eq,Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,_,hx⟩
    simpa [objective,hcol] using hx.symm
  · rintro rfl
    refine ⟨fun _ => 0,⟨by simp,?_⟩,by simp [objective]⟩
    intro π
    have le : parts T π ≤ 1 := Finset.card_image_le.trans h
    simp [Nat.sub_eq_zero_of_le le]

theorem small_guarantee (hp : ∀ e, 0 ≤ c e) (h : T.card ≤ 1) :
    Guaranteed G T c ∅ := by
  have a : valLP G T c = 0 := by rw [valLP,small_lp h,csInf_singleton]
  refine ⟨(tree_small h).mpr rfl,0,⟨⟨∅,empty_spans h,by simp [bill]⟩,?_⟩,?_⟩
  · rintro z ⟨X,_,rfl⟩
    exact Finset.sum_nonneg fun e _ => hp e
  · simp [a, small_lp h, bill, isLeast_singleton]

omit [DecidableEq V] [Fintype E] in
theorem costs_optimum (hp : ∀ e, 0 ≤ c e) (nt : T.Nonempty)
    (ho : Optimal G T 1 c F) : IsLeast (costs G T c) (bill c F) := by
  refine ⟨⟨F,(quota_one nt).mp ho.2.1,rfl⟩,?_⟩
  rintro _ ⟨A,ha,rfl⟩
  obtain ⟨L,hs,hf,hr⟩ := forest_spanning G A
  have sp : spans G L T := fun x hx y hy => (hr x y).mpr (ha x hx y hy)
  exact (ho.2.2 L hf ((quota_one nt).mpr sp)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hp i))

theorem finalize (hp : ∀ e, 0 ≤ c e) (tr : Tree G T F)
    (pay : bill c F ≤ factor * lp G T 1 c) : Guaranteed G T c F := by
  by_cases h : T.card ≤ 1
  · rw [(tree_small h).mp tr]
    exact small_guarantee hp h
  have nt := Finset.card_pos.mp (show 0 < T.card by omega)
  have feas : ∃ X, Forest G X ∧ Quota G X T 1 := ⟨F,tr.2.1,(quota_one nt).mpr tr.1⟩
  obtain ⟨O,ho⟩ := optimal_exists G c feas
  have lo := lp_le_forest G T 1 c hp O ho.1 ho.2.1
  obtain ⟨hpos, hzero⟩ := strict_cost pay lo
  refine ⟨tr,bill c O,costs_optimum hp nt ho,fun eq =>
    le_antisymm (hzero eq) (Finset.sum_nonneg (fun i _ => hp i)),hpos,?_⟩
  rw [same_values,same_lp]
  exact ⟨lp_minimum G T 1 c hp feas,lo,pay⟩
end

end ST
