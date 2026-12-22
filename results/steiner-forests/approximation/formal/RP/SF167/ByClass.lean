import RP.SF167.BucketWeight
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A S L B : Finset X} {x y z : X} {K : ℕ} {R : X → X → Prop}


variable {I : Type} {l : X → I} {w : X → ℚ} {L₀ δ : ℚ}
theorem Fan.every (a : Fan S) (h : A ⊆ S) (hk : 1≤K) (hd : 0 ≤ δ)
    (hL : L₀ ≤ δ*K) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hclose : ∀ x ∈ S,∀ y ∈ S,l x=l y → w x ≤ L₀*w y) :
    a.Covered A l w K δ := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|⟨v,hv⟩
    · subst A
      exact ⟨∅,empty_subset _,id,⟨by simp,by simp⟩,by simp,by simp⟩
    let G := A.filter fun x => l x=l v
    have sub : G ⊆ A := filter_subset ..
    have lt : A \ G ⊂ A := ⟨sdiff_subset,fun hh =>
      (mem_sdiff.mp (hh hv)).2 (mem_filter.mpr ⟨hv,rfl⟩)⟩
    have hl : a.Covered G l w K δ := by
      obtain ⟨B,hB,f,hf,he,hg⟩ := a.weighted (sub.trans h) hk hd hL
        (fun x hx => hw x (h (sub hx))) (fun x hx y hy =>
          hclose x (h (sub hx)) y (h (sub hy)) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
      exact ⟨B,hB,f,hf,fun x hx y hy hr _ => he x hx y hy hr,hg⟩
    have hc := hl.add (ih _ lt (lt.1.trans h)) (by
      intro x hx y hy hx'
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hx'.symm.trans
        (mem_filter.mp hx).2⟩))
    rwa [union_sdiff_of_subset sub] at hc

theorem Thin.cut (hr : Thin S R) (hk : 1≤K) (hd : 0 ≤ δ)
    (hL : L₀ ≤ δ*K) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hclose : ∀ x ∈ S,∀ y ∈ S,l x=l y → w x ≤ L₀*w y) :
    ∃ B ⊆ S,∃ f,Tags S K f ∧
    (∀ x ∈ S,∀ y ∈ S,R x y → l x=l y → x ∉ B → y ∉ B → f x=f y) ∧
    ∑ x ∈ B,w x ≤ 4*δ*∑ x ∈ S,w x := by
  obtain ⟨a,he⟩ := hr
  obtain ⟨B,hB,f,hf,hg,hh⟩ := a.every (Subset.refl S) hk hd hL hw hclose
  refine ⟨B,hB,f,hf,?_,hh⟩
  intro x hx y hy hr hxy h₁ h₂
  by_cases h : x=y
  · rw [h]
  rcases he hx hy h hr with hv|hv
  · exact hg x hx y hy hv hxy h₁ h₂
  exact (hg y hy x hx hv hxy.symm h₂ h₁).symm
end
end R67.Clusters
