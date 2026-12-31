import RP.SF165.Rate.Graph.Toggle

/-! We can force all inner bridges to be dark at once. For each bridge a
step coordinate detects precisely that bridge among all inner bridges.
A second map toggles every complementary pair without changing h or any
bridge. Both maps are defined before expanding by any new basis. -/
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h g e : E}

theorem Code.detector_bridge (c : Code G v) (h g : E) :
    ∃ f : M →ₗ[Bit] Bit, f (v h)=0 ∧
      ∀ i ∈ spine v h, f (v i) = if g=i then 1 else 0 := by
  by_cases hg : g ∈ spine v h
  · obtain ⟨Z,hZ⟩ := c.spine_iff.mp hg
    let d := c.gauges h
    refine ⟨d.stepL Z,d.root _,?_⟩
    intro i hi
    obtain ⟨U,hU⟩ := c.spine_iff.mp hi
    rw [d.stepL_eval c U Z hU]
    by_cases eq : U=Z
    · subst U
      rw [ite_eq_left rfl,ite_eq_left (Zone.bridge_unique c hZ hU)]
    have hn : g ≠ i := by
      intro e
      subst i
      exact eq (Zone.eq_of_shared (Zone.mem_inside.mp hU.1).2.1
        (Zone.mem_inside.mp hZ.1).2.1)
    rw [ite_eq_right eq,ite_eq_right hn]
  refine ⟨0,rfl,?_⟩
  intro i hi
  rw [ite_eq_right (show g ≠ i from fun he => hg (he.symm ▸ hi))]
  rfl

def Aligned (v : E → M) (h : E) (l : M →ₗ[Bit] Bit) :=
  l (v h)=1 ∧ ∀ i ∈ spine v h,l (v i)=0

theorem Code.aligned (c : Code G v) (h : E) :
    ∃ l, Aligned v h l := by
  obtain ⟨f,hf,_⟩ := separate
    (show v h ∉ (⊥ : Submodule Bit M) by simp [c.nonzero h])
  choose b hb using c.detector_bridge h
  let s := ∑ i ∈ spine v h, f (v i) • b i
  refine ⟨f-s,?_,?_⟩
  · simp [s,hf,LinearMap.sum_apply,fun i => (hb i).1]
  intro j hj
  have he : s (v j)=f (v j) := by
    unfold s
    rw [LinearMap.sum_apply]
    simp [fun i => (hb i).2 j hj,hj]
  rw [LinearMap.sub_apply,he,sub_self]

theorem Code.two_readers (c : Code G v) (h : E) :
    ∃ l : Bool → M →ₗ[Bit] Bit, (∀ b,Aligned v h (l b)) ∧
      ∀ i, Buddy v h i → l false (v i) + l true (v i) = 1 := by
  obtain ⟨f,hf,hu⟩ := c.aligned h
  obtain ⟨t,ht,hb,hg⟩ := c.toggle h
  refine ⟨fun b => if b then f+t else f,?_,?_⟩
  · rintro (_|_)
    · exact ⟨hf,hu⟩
    refine ⟨?_,?_⟩
    · simp [ht,hf]
    intro i hi
    simp [hu i hi,hg i hi]
  intro i hi
  change f (v i) + (f+t) (v i)=1
  rw [LinearMap.add_apply,add_self_cancel,hb _ hi]

end
end R65.Rate.Graph
