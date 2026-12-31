import DD.Physical
import KSum.Output

/-! The one-block specialization of KSum.Quota. The equivalence
and readback adapt ST/Slide and ST/Model from Edition2. -/
namespace DD
open KSum KSum.Physical Finset
variable {V E : Type} [DecidableEq E]
variable {G : Network V E} {T : Finset V} {F : Finset E}

theorem reversePath {x y : V} (h : Reach G F x y) : Reach G F y x := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact Network.compose G (.tail .refl (G.adj_symm s)) ih

theorem useEdge {e : E} (h : e ∈ F) : Reach G F (G.ends e).1 (G.ends e).2 :=
  .tail .refl ⟨e,by simp [active,h],Or.inl rfl⟩

theorem one_block (ne : T.Nonempty) : Quota G F T 1 ↔ spans G F T := by
  constructor
  · rintro ⟨R,hr,hc⟩ u hu v hv
    obtain ⟨s,hs,h⟩ := hr.covers u hu
    obtain ⟨t,ht,g⟩ := hr.covers v hv
    have e := Finset.card_le_one.mp hc.le s hs t ht
    subst t
    exact h.trans (reversePath g)
  · intro h
    obtain ⟨t,ht⟩ := ne
    refine ⟨{t},⟨singleton_subset_iff.mpr ht,
      fun u hu => ⟨t,mem_singleton_self t,h u hu t ht⟩,?_⟩,card_singleton _⟩
    intro a ha b hb _
    exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm

theorem no_edges (s : T.card ≤ 1) : spans G ∅ T := by
  intro u hu v hv
  have := Finset.card_le_one.mp s u hu v hv
  subst u
  exact .refl

variable [DecidableEq V]

theorem small_tree (s : T.card ≤ 1) : Tree G T ∅ := by
  refine ⟨no_edges s, by simp [Forest], ?_, fun _ => rfl⟩
  simpa only [vertices,image_empty,union_empty] using no_edges (G := G) s

theorem solution_tree (s : 2 ≤ T.card) (a : solution G T 1 F) : Tree G T F := by
  have hl := (one_block (card_pos.mp (by omega : 0 < T.card))).mp a.2.1
  refine ⟨hl,a.1,?_,by omega⟩
  have conn (u : V) (hu : u ∈ vertices G T F) : ∃ t ∈ T, Reach G F t u := by
    rcases mem_union.mp hu with top|right
    · rcases mem_union.mp top with hv|left
      · exact ⟨u,hv,.refl⟩
      obtain ⟨e,he,rfl⟩ := mem_image.mp left
      exact a.2.2 e he
    obtain ⟨e,he,rfl⟩ := mem_image.mp right
    obtain ⟨t,ht,h⟩ := a.2.2 e he
    exact ⟨t,ht,h.trans (useEdge he)⟩
  intro x hx y hy
  obtain ⟨u,hu,p⟩ := conn x hx
  obtain ⟨v,hv,q⟩ := conn y hy
  exact ((reversePath p).trans (hl u hu v hv)).trans q

theorem prune_tree (h : spans G F T) : ∃ A ⊆ F, Tree G T A := by
  by_cases ht : T.card ≤ 1
  · exact ⟨∅,empty_subset _,small_tree ht⟩
  have nt := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨A,hA,hs⟩ := prune G T 1 ((one_block nt).mpr h)
  exact ⟨A,hA,solution_tree (by omega) hs⟩

omit [DecidableEq V] in
theorem best_exists [Fintype E] (c : E → ℝ) (ne : ∃ F, spans G F T) :
    ∃ A, spans G A T ∧ ∀ B, spans G B T → bill c A ≤ bill c B := by
  classical
  let pool := (univ : Finset E).powerset.filter (fun A => spans G A T)
  obtain ⟨F,hF⟩ := ne
  have hn : pool.Nonempty := ⟨F,by simp [pool,hF]⟩
  obtain ⟨A,m,p⟩ := Finset.exists_min_image pool (bill c) hn
  exact ⟨A,(mem_filter.mp m).2,fun B b => p B (by simp [pool,b])⟩

theorem compare_all [Fintype E] {c : E → ℝ} (hc : ∀ e, 0 ≤ c e)
    {r : ℝ} (hr : r < 23/18) (h : Tree G T F)
    (bound : ∀ A, spans G A T → bill c F ≤ r * bill c A) :
    Quality G T c F := by
  obtain ⟨A,ha,least⟩ := best_exists c ⟨F,h.1⟩
  refine ⟨h,bill c A,⟨⟨A,ha,rfl⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨B,hB,rfl⟩
    exact least B hB
  · intro he
    exact le_antisymm (by simpa [he] using bound A ha) (sum_nonneg fun i _ => hc i)
  · intro pos
    exact (bound A ha).trans_lt (mul_lt_mul_of_pos_right hr pos)
end DD
