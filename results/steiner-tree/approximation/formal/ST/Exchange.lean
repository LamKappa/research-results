import KSum.Exchange

/-! Retained link IDs are never identified by their endpoints.
    All edges of the insertion J stay present while the old choices are changed. -/
namespace ST
open KSum Physical
variable {V I : Type} [DecidableEq I]
variable {G : Network V I} {S F J : Finset I} {x y z : V}

theorem rev (h : Reach G S x y) : Reach G S y x := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact (Relation.ReflTransGen.single (G.adj_symm s)).trans ih

theorem step {e : I} (h : e ∈ S) : Reach G S (G.ends e).1 (G.ends e).2 :=
  .tail .refl ⟨e, by simp [active,h],Or.inl (Prod.eta _)⟩

/-- Every nontrivial path not already in an old subforest reaches a
vertex of the newcomer in its own connected component. -/
theorem meet_new {U : Finset V} (cover : ∀ j ∈ J, (G.ends j).1 ∈ U ∧ (G.ends j).2 ∈ U)
    (h : Reach G (F ∪ J) x y) :
    Reach G F x y ∨ ∃ t ∈ U, Reach G (F ∪ J) x t := by
  induction h with
  | refl => exact .inl .refl
  | @tail v w h s ih =>
    obtain ⟨i,hi,e⟩ := s
    have hmem : i ∈ F ∪ J := by simpa [active] using hi
    rcases Finset.mem_union.mp hmem with a | b
    · exact ih.imp_left fun p => .tail p ⟨i,by simp [active,a],e⟩
    have hv : v ∈ U := by
      have k := cover i b
      rcases e with e | e
      · rw [e] at k; exact k.1
      · rw [e] at k; exact k.2
    exact .inr ⟨v,hv,h⟩

/-- A link of the old forest that is absent but spanned must hit the newcomer. -/
theorem hit {U : Finset V} (cover : ∀ j ∈ J, (G.ends j).1 ∈ U ∧ (G.ends j).2 ∈ U)
    (orig : Forest G S) (old : F ⊆ S) {i : I} (is : i ∈ S) (out : i ∉ F)
    (h : Reach G (F ∪ J) (G.ends i).1 (G.ends i).2) :
    ∃ t ∈ U, Reach G (F ∪ J) (G.ends i).1 t := by
  apply (meet_new cover h).resolve_left
  apply mt (reach_mono G (show F ⊆ S.erase i from ?_))
  · exact orig i is
  exact fun j hj => Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ hj), old hj⟩

structure Join (G : Network V I) (S J F : Finset I) : Prop where
  old : F ⊆ S
  acyclic : Forest G (F ∪ J)
  size : (F ∪ J).card = S.card

/-- After removing a retained edge, restoring a separated old pair works. -/
theorem Join.put (h : Join G S J F) (diff : Disjoint S J)
    {a i : I} (aF : a ∈ F) (iS : i ∈ S)
    (hi : ¬ Reach G (F.erase a ∪ J) (G.ends i).1 (G.ends i).2) :
    Join G S J (insert i (F.erase a)) := by
  have an : a ∉ J := Finset.disjoint_left.mp diff (h.old aF)
  have eq : F.erase a ∪ J = (F ∪ J).erase a := by
    ext j
    simp only [Finset.mem_union, Finset.mem_erase]
    by_cases e : j = a
    · subst j; simp [an]
    simp [e]
  have ni : i ∉ F.erase a ∪ J := fun hi' => hi (step hi')
  refine ⟨Finset.insert_subset iS ((Finset.erase_subset ..).trans h.old),?_,?_⟩
  · rw [Finset.insert_union]
    refine (forest_insert_iff G ni).mpr ⟨?_,hi⟩
    rw [eq]; exact h.acyclic.mono _ (Finset.erase_subset ..)
  · rw [Finset.insert_union, Finset.card_insert_of_notMem ni, eq,
      Finset.card_erase_add_one (Finset.mem_union_left J aF),h.size]

/-- The C,E exchange. A fresh spanning tree on its terminal set
cannot have edges on both sides of the current bridge. -/
theorem switch {U : Finset V} (orig : Forest G S) (diff : Disjoint S J)
    (cover : ∀ j ∈ J, (G.ends j).1 ∈ U ∧ (G.ends j).2 ∈ U)
    (conn : spans G J U) (h : Join G S J F)
    {a c e : I} (aF : a ∈ F) (cs : c ∈ S) (es : e ∈ S) (co : c ∉ F) (eo : e ∉ F)
    (l : (G.ends a).1 = (G.ends c).1) (r : (G.ends a).2 = (G.ends e).1) :
    Join G S J (insert c (F.erase a)) ∨ Join G S J (insert e (F.erase a)) := by
  by_cases ch : Reach G (F.erase a ∪ J) (G.ends c).1 (G.ends c).2
  · by_cases eh : Reach G (F.erase a ∪ J) (G.ends e).1 (G.ends e).2
    · have old := (Finset.erase_subset a F).trans h.old
      obtain ⟨u,hu,xu⟩ := hit cover orig old cs (fun h' => co (Finset.mem_of_mem_erase h')) ch
      obtain ⟨v,hv,yv⟩ := hit cover orig old es (fun h' => eo (Finset.mem_of_mem_erase h')) eh
      have uv := reach_mono G (Finset.subset_union_right (s₁ := F.erase a)) (conn u hu v hv)
      have an : a ∉ J := Finset.disjoint_left.mp diff (h.old aF)
      have sub : F.erase a ∪ J ⊆ (F ∪ J).erase a := by
        intro j hj
        rcases Finset.mem_union.mp hj with hz|hz
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
            Finset.mem_union_left _ (Finset.mem_of_mem_erase hz)⟩
        exact Finset.mem_erase.mpr ⟨fun eq => an (eq ▸ hz), Finset.mem_union_right _ hz⟩
      apply False.elim
      apply h.acyclic a (Finset.mem_union_left _ aF)
      rw [l,r]
      exact reach_mono G sub ((xu.trans uv).trans (rev yv))
    · exact .inr (h.put diff aF es eh)
  · exact .inl (h.put diff aF cs ch)
end ST
