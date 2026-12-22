import RP.SF167.StrandCharge
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}

variable {ι : Type} {N K L : Finset ι} {b t : ι} {r : ι → V} {y₀ m : ι → ℚ} {z c c' d' : ℚ}
variable {s : ι → V} {radius : ι → ℚ} {α : ℚ}


theorem real_roots
    (hh : ∀ b ∈ K, g.nearRoot H U (r b) (radius b)) :
    ∃ s A, (∀ x,A x ⊆ H) ∧ g.Light U K r radius s A (g.bill H) := by
  rcases K.eq_empty_or_nonempty with h0|⟨b,hb⟩
  · subst K
    exact ⟨r,fun _ => ∅,fun _ => empty_subset _,by simp,by simp [g.bill_nn],by simp,by simp⟩
  have : Nonempty V := ⟨r b⟩
  choose! s p hs hp he hc using fun i hi => g.closest_root (hh i hi)
  let A := fun v => (K.filter fun b => s b=v).biUnion p
  have hd (v w) (hn : v≠w) : Disjoint (A v) (A w) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨b,hb,hi⟩ := mem_biUnion.mp hi
    obtain ⟨t,ht,hj⟩ := mem_biUnion.mp hj
    obtain ⟨hb,h1⟩ := mem_filter.mp hb
    obtain ⟨ht,h2⟩ := mem_filter.mp ht
    have hne : s b ≠ s t := fun h => hn (h1.symm.trans (h.trans h2))
    exact disjoint_left.mp ((hs b hb).apart (hp _ hb) (he _ hb)
      (hs t ht) (hp _ ht) (he _ ht) hne) hi hj
  have hl (x) : A x ⊆ H :=
    biUnion_subset.mpr fun _ hi => (hs _ (mem_filter.mp hi).1).material
  refine ⟨s,A,hl,fun _ h => (hs _ h).member,?_,hd,?_⟩
  · have h1 : (↑U : Set V).PairwiseDisjoint A := fun _ _ _ _ hn => hd _ _ hn
    unfold bill
    rw [← sum_biUnion h1]
    apply g.bill_mono
    intro i hi
    obtain ⟨v,_,hi⟩ := mem_biUnion.mp hi
    obtain ⟨b,hb,hi⟩ := mem_biUnion.mp hi
    exact (hs _ (mem_filter.mp hb).1).material hi
  intro b hb
  have h1 : b ∈ K.filter fun i => s i=s b := mem_filter.mpr ⟨hb,rfl⟩
  exact ⟨p b,subset_biUnion_of_mem _ h1,(hs _ hb).route,hc _ hb⟩


end
end R67.Net
