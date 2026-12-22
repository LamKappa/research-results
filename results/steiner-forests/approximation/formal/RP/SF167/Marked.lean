import RP.SF167.Laminar

namespace R67.Split
noncomputable section
open Finset
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E T M : Finset I} {A B : Finset V} {r x y : V} {i : I}

/-- A positive marked edge carries two live adjacent vertices. -/
def Witnessed (s : I → Finset V) (E A₀ : Finset I) (S : Finset V) : Prop :=
  ∀ i ∈ A₀, ∃ x ∈ S, ∃ y ∈ S, UniquePair s E i x y

def Represents (s : I → Finset V) (E : Finset I) (A B : Finset V) :=
  ∀ x ∈ A, ∃ y ∈ B, Same s E x y

omit [DecidableEq V] in
theorem witness_move (hm : M ⊆ E) (h : Witnessed s E M A) (hr : Represents s E A B) :
    Witnessed s E M B := by
  intro i hi
  obtain ⟨x,hx,y,hy,h1,h2,h3⟩ := h i hi
  obtain ⟨u,hu,he⟩ := hr x hx
  obtain ⟨v,hv,hf⟩ := hr y hy
  refine ⟨u,hu,v,hv,?_,?_,?_⟩
  · exact (he i (hm hi)).mp h1
  · exact fun hq => h2 ((hf i (hm hi)).mpr hq)
  · exact ((he.symm.sub (erase_subset _ _)).trans h3).trans (hf.sub (erase_subset _ _))

omit [DecidableEq I] in
theorem side_preserved (hr : Represents s E A B) {i : I} (hi : i ∈ E)
    (hs : (side s A i).Nonempty) : (side s B i).Nonempty := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  obtain ⟨y,hy,he⟩ := hr x ha
  exact ⟨y,mem_inter.mpr ⟨hy,(he _ hi).mp hb⟩⟩

omit [DecidableEq I] in
theorem side_inj (hr : Represents s E A B) (hi : Set.InjOn (side s A) E) :
    Set.InjOn (side s B) E := by
  intro i h1 j h2 heq
  apply hi h1 h2
  ext x
  by_cases hx : x ∈ A
  · obtain ⟨y,hy,he⟩ := hr x hx
    have hy' : y ∈ side s B i ↔ y ∈ side s B j := by rw [heq]
    simp only [side,mem_inter,hy,true_and] at hy'
    simp only [side,mem_inter,hx,true_and,he _ h1,he _ h2,hy']
  · simp [side,hx]

theorem erase_vertex (h : UniquePair s E i x y) (hy : y ∈ A) :
    Represents s (E.erase i) A (A.erase x) := by
  intro z hz
  by_cases he : z=x
  · subst z
    exact ⟨y,mem_erase.mpr ⟨fun eq => h.2.1 (eq.symm ▸ h.1),hy⟩,h.2.2⟩
  · exact ⟨z,mem_erase.mpr ⟨he,hz⟩,Same.refl _ _ _⟩

theorem marked_count (hn : Nested s E) (hr : r ∈ A) (h0 : ∀ i ∈ E, r ∉ s i)
    (hs : ∀ i ∈ E, (side s A i).Nonempty) (hi : Set.InjOn (side s A) E)
    (hm : M ⊆ E) (hw : Witnessed s E M A) :
    E.card + M.card ≤ 2*(A.card-1) := by
  induction M using Finset.strongInductionOn generalizing A E with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with h|⟨i,h⟩
    · rw [h,card_empty,Nat.add_zero]
      exact plain_count hn hr h0 hs hi
    obtain ⟨x,hx,y,hy,hu⟩ := hw i h
    have hx' : r ≠ x := fun e => h0 _ (hm h) (e.symm ▸ hu.1)
    have he := erase_vertex hu hy
    have hsub : M.erase i ⊆ E.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_erase.mp hj).1,hm (mem_erase.mp hj).2⟩
    have hwork : Witnessed s (E.erase i) (M.erase i) A := by
      intro j hj
      obtain ⟨a,ha,b,hb,h1,h2,h3⟩ := hw j (mem_erase.mp hj).2
      refine ⟨a,ha,b,hb,h1,h2,h3.sub ?_⟩
      intro t ht
      exact mem_erase.mpr ⟨(mem_erase.mp ht).1,(mem_erase.mp (mem_erase.mp ht).2).2⟩
    have recu := ih (M.erase i) (erase_ssubset h) (hn.sub (erase_subset i E))
      (mem_erase.mpr ⟨hx',hr⟩) (fun j hj => h0 j (mem_erase.mp hj).2)
      (fun j hj => side_preserved he hj (hs _ (mem_erase.mp hj).2))
      (side_inj he (hi.mono (fun _ h' => (mem_erase.mp h').2))) hsub (witness_move hsub hwork he)
    have hp := card_pos.mpr (show (A.erase x).Nonempty from ⟨r,mem_erase.mpr ⟨hx',hr⟩⟩)
    rw [card_erase_of_mem (hm h),card_erase_of_mem h,card_erase_of_mem hx] at recu
    rw [card_erase_of_mem hx] at hp
    omega
end
end R67.Split
