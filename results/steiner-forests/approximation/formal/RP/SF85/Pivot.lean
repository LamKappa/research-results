import RP.SF85.Affine
namespace R85.RationalLP
open Finset
noncomputable section
open scoped Classical

variable {X I : Type} {A B : Finset X} {i : X}
    {f g : (X → ℝ) → ℝ} {v w : X → ℝ}

variable [Fintype I] {t : ℝ} {a : I → ℚ} {d : I → (X → ℝ) → ℝ}


theorem slide_left (hd : ∀ j, Allowed A (d j)) (z : X → ℝ)
    (hs : ∀ j, (a j:ℝ)*t+d j z ≤ 0) :
    ∃ q, Allowed A q ∧ q z ≤ t ∧ ∀ j, (a j:ℝ)*q z+d j z ≤ 0 := by
  let L := univ.filter fun j => (a j:ℝ) < 0
  have hh : ∃ q, Allowed A q ∧ q z ≤ t ∧
      ∀ j ∈ L, -d j z / (a j:ℝ) ≤ q z := by
    by_cases h : L.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image L (fun j => -d j z/(a j:ℝ)) h
      refine ⟨_,(hd i).neg.divided (a i),?_,hmax⟩
      have hn : (a i:ℝ)<0 := (mem_filter.mp hi).2
      apply (div_le_iff_of_neg hn).mpr
      linarith only [hs i]
    have hn : L=∅ := not_nonempty_iff_eq_empty.mp h
    refine ⟨_,Allowed.flat ((⌊t⌋:ℤ):ℚ),?_,by simp [hn]⟩
    simpa using Int.floor_le t
  obtain ⟨q,hq,h1,h2⟩ := hh
  refine ⟨q,hq,h1,?_⟩
  intro j
  by_cases h : (a j:ℝ)<0
  · have h3 := (div_le_iff_of_neg h).mp (h2 _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    linarith only [h3]
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 (le_of_not_gt h)) le_rfl).trans (hs j)

theorem substitute (hd : ∀ j, Allowed A (d j)) (z : X → ℝ)
    (hs : ∀ j, (a j:ℝ)*t+d j z ≤ 0) (c : ℚ) :
    ∃ q, Allowed A q ∧ (c:ℝ)*q z ≤ (c:ℝ)*t ∧ ∀ j, (a j:ℝ)*q z+d j z ≤ 0 := by
  rcases le_total 0 (c:ℝ) with he|he
  · obtain ⟨q,hq,h1,h2⟩ := slide_left hd z hs
    exact ⟨q,hq,mul_le_mul_of_nonneg_left h1 he,h2⟩
  have h : ∀ j, (((-a j):ℚ):ℝ) * (-t)+d j z ≤ 0 := by
    intro j;simpa using hs j
  obtain ⟨q,hq,h1,h2⟩ := slide_left (a:=fun j => -a j) hd z h
  refine ⟨_,hq.neg,mul_le_mul_of_nonpos_left (by linarith only [h1]) he,?_⟩
  intro j
  simpa using h2 j

theorem descend [DecidableEq X] (f : I → (X → ℝ) → ℝ)
    (hf : ∀ j, Allowed A (f j)) (hg : Allowed A g) (z : X → ℝ)
    (h : ∀ j, f j z ≤ 0) :
    ∃ y : X → ℚ, (∀ j, f j (fun i => y i) ≤ 0) ∧ g (fun i => y i) ≤ g z := by
  induction A using Finset.induction_on generalizing f g with
  | empty =>
    refine ⟨0,fun j => ((hf j).depends (w:=z) (by simp)).trans_le (h j),
      (hg.depends (by simp)).le⟩
  | @insert i S hi ih =>
    choose a d hd he using fun j => (hf j).separate
    obtain ⟨c,r,hr,hr'⟩ := hg.separate
    have hs : ∀ j, (a j:ℝ)*z i+d j z ≤ 0 := by intro j;rw [← he];exact h _
    obtain ⟨q,hq,h1,h2⟩ := substitute hd z hs c
    obtain ⟨v,hv,hc⟩ := ih _ (fun j => (hq.mul (a j)).add (hd j)) ((hq.mul c).add hr) h2
    obtain ⟨w,hw⟩ := hq.rational v
    let y := Function.update v i w
    have ha (j) (hj : j ∈ S) : (y j:ℝ)=v j := by
      have hne : j≠i := fun e => hi (e ▸ hj)
      simp [y,hne]
    have hy : (y i:ℝ)=q (fun j => v j) := by simp [y,hw]
    refine ⟨y,?_,?_⟩
    · intro j
      rw [he,hy,(hd j).depends ha]
      exact hv j
    · rw [hr',hr' z,hy,hr.depends ha]
      exact hc.trans (add_le_add h1 le_rfl)
end
end R85.RationalLP

