import RP.SF167.BlockTags
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A S L B : Finset X} {x y z : X} {K : ℕ} {R : X → X → Prop}

namespace Fan
variable {a : Fan S}

def fence (a : Fan S) (A : Finset X) (x : X) := A ∩ insert x (a.later x)

theorem small_fence (hx : x ∈ S) (a : Fan S) (A : Finset X) :
    (a.fence A x).card ≤ 4 :=
  (card_le_card inter_subset_right).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (a.size x hx) 1))

theorem combine (h : A ⊆ S)
    {f g : X → X} (hf : a.keeps (a.cone A x) {x} f)
    (hg : a.keeps (A \ a.cone A x) B g) :
    a.keeps A (a.fence A x ∪ B) (paste (a.cone A x) f g) := by
  intro y hy z hz he hy' hz'
  have h₁ : y ≠ x := fun hyx => hy' (mem_union_left _ (mem_inter.mpr
    ⟨hy,mem_insert.mpr (.inl hyx)⟩))
  have h₂ : z ≠ x := fun hzx => hz' (mem_union_left _ (mem_inter.mpr
    ⟨hz,mem_insert.mpr (.inl hzx)⟩))
  by_cases hy₀ : y ∈ a.cone A x
  · have hz₀ : z ∈ a.cone A x := by
      rcases (in_cone.mp hy₀).neighbor h hz he with h'|h'
      · exact in_cone.mpr h'
      exact (hz' (mem_union_left _ (mem_inter.mpr ⟨hz,mem_insert_of_mem h'⟩))).elim
    rw [paste_on _ _ hy₀,paste_on _ _ hz₀]
    exact hf _ hy₀ _ hz₀ he (fun h => h₁ (mem_singleton.mp h)) (fun h => h₂ (mem_singleton.mp h))
  have hz₀ : z ∉ a.cone A x :=
    fun hv => hy₀ (in_cone.mpr ((in_cone.mp hv).follow hy he))
  rw [paste_off _ _ hy₀,paste_off _ _ hz₀]
  exact hg _ (mem_sdiff.mpr ⟨hy,hy₀⟩) _ (mem_sdiff.mpr ⟨hz,hz₀⟩) he
    (fun h => hy' (mem_union_right _ h)) (fun h => hz' (mem_union_right _ h))

theorem divide (a : Fan S) (hk : 1≤K) (h : A ⊆ S) :
    ∃ B ⊆ A,∃ f,Tags A K f ∧ a.keeps A B f ∧ B.card * K ≤ 4*A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hc : ∀ x ∈ A,(a.cone A x).card ≤ K
    · obtain ⟨f,hf,he⟩ := a.short h hc
      exact ⟨∅,empty_subset _,f,hf,he,by simp⟩
    push Not at hc
    obtain ⟨v,hv,hv'⟩ := hc
    obtain ⟨x,hx,hmin⟩ := exists_min_image _ a.time
      (show (A.filter fun y => K < (a.cone A y).card).Nonempty from
        ⟨v,mem_filter.mpr ⟨hv,hv'⟩⟩)
    obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
    obtain ⟨f,hf,he⟩ := a.excise hk h hx₀ (fun y hy hl =>
      le_of_not_gt fun ht => hl.not_ge (hmin _ (mem_filter.mpr ⟨hy,ht⟩)))
    let C := a.cone A x
    have sub : C ⊆ A := a.subcone ..
    have eq : C ∪ (A \ C) = A := union_sdiff_of_subset sub
    have dis : Disjoint C (A \ C) := disjoint_sdiff_self_right
    have lt : A \ C ⊂ A := ⟨sdiff_subset,fun h' =>
      (mem_sdiff.mp (h' hx₀)).2 (in_cone.mpr (.root hx₀))⟩
    obtain ⟨B,hB,g,hg,hg',hm⟩ := ih _ lt (lt.1.trans h)
    have hf₁ := hf.paste_ok hg dis
    rw [eq] at hf₁
    refine ⟨_,union_subset inter_subset_left (hB.trans lt.1),_,hf₁,combine h he hg',?_⟩
    have hc : (A \ C).card+C.card=A.card := card_sdiff_add_card_eq_card sub
    calc
      _ ≤ ((a.fence A x).card+B.card)*K := Nat.mul_le_mul_right _ (card_union_le ..)
      _ = (a.fence A x).card*K+B.card*K := Nat.add_mul ..
      _ ≤ 4*C.card+4*(A \ C).card := Nat.add_le_add
        (Nat.mul_le_mul (a.small_fence (h hx₀) A) hx₁.le) hm
      _ = _ := by rw [←Nat.mul_add,Nat.add_comm,hc]

end Fan
end
end R67.Clusters
