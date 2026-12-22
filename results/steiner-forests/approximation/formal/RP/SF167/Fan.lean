import RP.SF167.Constants
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A S L B : Finset X} {x y z : X} {K : ℕ} {R : X → X → Prop}


structure Fan (S : Finset X) where
  time : X → ℕ
  later : X → Finset X
  uniq : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → time x = time y → x=y
  size : ∀ x ∈ S,(later x).card ≤ 3
  inc : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ later x → time x < time y
  inside : ∀ ⦃x⦄,x ∈ S → ∀ ⦃y⦄,y ∈ later x → y ∈ S
  side : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ later x → ∀ ⦃z⦄, z ∈ later x →
    y≠z → z ∈ later y ∨ y ∈ later z

def Thin (S : Finset X) (R : X → X → Prop) :=
  ∃ f : Fan S,∀ ⦃x⦄,x ∈ S → ∀ ⦃y⦄,y ∈ S → x ≠ y → R x y → y ∈ f.later x ∨ x ∈ f.later y

theorem vacuous (R : X → X → Prop) : Thin ∅ R := by
  refine ⟨⟨fun _ => 0,fun _ => ∅,by simp,by simp,by simp,by simp,by simp⟩,by simp⟩

theorem extend (a : Fan (S.erase x)) (_hx : x ∈ S)
    (hL : L ⊆ S.erase x) (hs : L.card ≤ 3)
    (hc : ∀ y ∈ L,∀ z ∈ L,y≠z → z ∈ a.later y ∨ y ∈ a.later z) :
    ∃ b : Fan S,b.later x = L ∧ ∀ y ≠ x,b.later y = a.later y := by
  let t := fun v => if v=x then 0 else a.time v+1
  let e := fun v => if v=x then L else a.later v
  have h₁ : ∀ ⦃u⦄,u ∈ S → ∀ ⦃v⦄,v ∈ S → t u=t v → u=v := by
    intro u hu v hv
    by_cases h : u=x
    · subst u
      by_cases h' : v=x
      · exact fun _ => h'.symm
      simp [t,h']
    by_cases h' : v=x
    · simp [t,h,h']
    simp only [t,ite_eq_right h,ite_eq_right h',Nat.add_right_cancel_iff]
    exact a.uniq (mem_erase.mpr ⟨h,hu⟩) (mem_erase.mpr ⟨h',hv⟩)
  have h₂ : ∀ u ∈ S,(e u).card ≤ 3 := by
    intro u hu
    by_cases h : u=x
    · simpa [e,h] using hs
    simpa [e,h] using a.size u (mem_erase.mpr ⟨h,hu⟩)
  have h₃ : ∀ ⦃u⦄,u ∈ S → ∀ ⦃v⦄,v ∈ e u → t u < t v := by
    intro u hu v hv
    by_cases h : u=x
    · have hn := (mem_erase.mp (hL (show v ∈ L by simpa [e,h] using hv))).1
      simp [t,h,hn]
    rw [show e u=a.later u from ite_eq_right h] at hv
    have hn : v ≠ x := (mem_erase.mp (a.inside (mem_erase.mpr ⟨h,hu⟩) hv)).1
    simpa [t,h,hn] using a.inc (mem_erase.mpr ⟨h,hu⟩) hv
  have h₄ (u) (hu : u ∈ S) : e u ⊆ S.erase x := by
    intro v hv
    by_cases h : u=x
    · exact hL (by simpa [e,h] using hv)
    exact a.inside (mem_erase.mpr ⟨h,hu⟩) (by simpa [e,h] using hv)
  refine ⟨⟨t,e,h₁,h₂,h₃,fun u hu _ h => (mem_erase.mp (h₄ u hu h)).2,?_⟩,
    by simp [e],fun y hy => ite_eq_right hy⟩
  intro u hu y hy z hz hn
  have ey := (mem_erase.mp (h₄ u hu hy)).1
  have ez := (mem_erase.mp (h₄ u hu hz)).1
  simp only [e,ite_eq_right ey,ite_eq_right ez]
  by_cases h : u=x
  · exact hc y (by simpa [e,h] using hy) z (by simpa [e,h] using hz) hn
  exact a.side (mem_erase.mpr ⟨h,hu⟩) (by simpa [e,h] using hy) (by simpa [e,h] using hz) hn

theorem grow (hx : x ∈ S) (hL : L ⊆ S.erase x) (hs : L.card ≤ 3)
    (hN : ∀ y ∈ S, y≠x → R x y ∨ R y x → y ∈ L) {R' : X → X → Prop}
    (hA : ∀ y ∈ S.erase x,∀ z ∈ S.erase x,y≠z → R y z ∨ y ∈ L ∧ z ∈ L → R' y z ∨ R' z y)
    (hi : Thin (S.erase x) R') : Thin S R := by
  obtain ⟨a,ha⟩ := hi
  have he (y) (hy : y ∈ S.erase x) (z) (hz : z ∈ S.erase x) (hn : y≠z)
      (hr : R y z ∨ y ∈ L ∧ z ∈ L) : z ∈ a.later y ∨ y ∈ a.later z := by
    rcases hA y hy z hz hn hr with h|h
    · exact ha hy hz hn h
    exact (ha hz hy (Ne.symm hn) h).symm
  obtain ⟨b,hb,hc⟩ := extend a hx hL hs fun y hy z hz hn =>
    he y (hL hy) z (hL hz) hn (.inr ⟨hy,hz⟩)
  refine ⟨b,?_⟩
  intro y hy z hz hn h
  by_cases h₁ : y=x
  · subst y; rw [hb];exact .inl (hN z hz (Ne.symm hn) (.inl h))
  by_cases h₂ : z=x
  · subst z; rw [hb];exact .inr (hN y hy hn (.inr h))
  rw [hc _ h₁,hc _ h₂]
  exact he _ (mem_erase.mpr ⟨h₁,hy⟩) _ (mem_erase.mpr ⟨h₂,hz⟩) hn (.inl h)
end
end R67.Clusters
