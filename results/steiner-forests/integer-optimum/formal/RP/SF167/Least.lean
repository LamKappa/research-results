import RP.SF167.Affine

/-! A finite, feasible rational linear program of nonnegative value attains
a rational minimum. This elimination is a proof, not an LP algorithm used in rounding. -/
namespace R67.RationalLP
open Finset
noncomputable section
open scoped Classical

variable {X I : Type} [Fintype I]

private theorem left_end (a d : I → ℝ) (c r t : ℝ)
    (hc : 0 ≤ c) (ht : c = 0 → 0 ≤ t)
    (h : ∀ j, a j*t + d j ≤ 0)
    (hb : ∀ s : ℝ, (∀ j, a j*s+d j ≤ 0) → 0 ≤ c*s+r) :
    ∃ s, (s=0 ∨ ∃ j, s= -d j/a j) ∧ c*s ≤ c*t ∧ ∀ j, a j*s+d j ≤ 0 := by
  let L := univ.filter (fun j => a j < 0)
  by_cases hL : L.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image L (fun j => -d j/a j) hL
    have hl : -d i/a i ≤ t := by
      apply (div_le_iff_of_neg (mem_filter.mp hi).2).mpr
      linarith only [h i]
    refine ⟨_,Or.inr ⟨i,rfl⟩,mul_le_mul_of_nonneg_left hl hc,?_⟩
    intro j
    by_cases hn : a j < 0
    · have hw := (div_le_iff_of_neg hn).mp (hm j (mem_filter.mpr ⟨mem_univ _,hn⟩))
      linarith only [hw]
    exact (add_le_add (mul_le_mul_of_nonneg_left hl (le_of_not_gt hn)) le_rfl).trans (h j)
  have hs (s : ℝ) (hw : s ≤ t) (j : I) : a j*s+d j ≤ 0 := by
    have hn : 0 ≤ a j := le_of_not_gt fun hj => hL ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hw hn) le_rfl).trans (h j)
  rcases hc.eq_or_lt with ho|hp
  · exact ⟨0,Or.inl rfl,mul_le_mul_of_nonneg_left (ht ho.symm) hc,hs _ (ht ho.symm)⟩
  let s := min t ((-r-1)/c)
  have h1 := (le_div_iff₀ hp).mp (show s ≤ (-r-1)/c from min_le_right ..)
  have h2 := hb s (hs _ (min_le_left ..))
  linarith only [h1,h2]

theorem finite_end (a d : I → ℝ) (c r t : ℝ)
    (h : ∀ j, a j*t + d j ≤ 0)
    (hb : ∀ s : ℝ, (∀ j, a j*s+d j ≤ 0) → 0 ≤ c*s+r) :
    ∃ s, (s=0 ∨ ∃ j, s= -d j/a j) ∧ c*s ≤ c*t ∧ ∀ j, a j*s+d j ≤ 0 := by
  by_cases hd : 0 ≤ c ∧ (c=0 → 0 ≤ t)
  · exact left_end a d c r t hd.1 hd.2 h hb
  have hc : 0 ≤ -c := by
    by_contra! hp
    exact hd ⟨by linarith, fun hh => by linarith⟩
  have ht : -c=0 → 0 ≤ -t := by
    intro h0
    by_contra! hn
    exact hd ⟨by linarith, fun _ => by linarith⟩
  have h1 : ∀ j, (-a j)*(-t) + d j ≤ 0 := by simpa using h
  have h2 (s : ℝ) (hs : ∀ j, (-a j)*s + d j ≤ 0) : 0 ≤ -c*s+r := by
    simpa using hb (-s) (by simpa using hs)
  obtain ⟨s,hk,hs,hj⟩ := left_end (fun i => -a i) d (-c) r (-t) hc ht h1 h2
  refine ⟨-s,?_,by simpa using hs,by simpa using hj⟩
  rcases hk with h0|⟨i,hi⟩
  · exact Or.inl (by rw [h0,neg_zero])
  exact Or.inr ⟨i,by rw [hi,div_neg,neg_neg]⟩

variable {A : Finset X} {g : (X → ℝ) → ℝ} [DecidableEq X]

private theorem offkey {i : X} (hi : i ∉ A) (x : X → ℝ) (s : ℝ) :
    ∀ j ∈ A, Function.update x i s j = x j := by
  intro j hj
  exact Function.update_of_ne (fun e : j=i => hi (e ▸ hj)) _ _

private theorem choices (f : I → (X → ℝ) → ℝ)
    (hf : ∀ j, Allowed A (f j)) (hg : Allowed A g)
    (hb : ∀ z, (∀ j, f j z ≤ 0) → 0 ≤ g z) :
    ∃ B : Finset (X → ℚ), ∀ z, (∀ j, f j z ≤ 0) →
      ∃ r ∈ B, (∀ j, f j (fun x => r x) ≤ 0) ∧ g (fun x => r x) ≤ g z := by
  induction A using Finset.induction_on generalizing f g with
  | empty =>
    refine ⟨{0},fun z hz => ⟨0,mem_singleton_self _,?_,?_⟩⟩
    · exact fun j => ((hf j).depends (w:=z) (by simp)).trans_le (hz j)
    · exact (hg.depends (by simp)).le
  | @insert i S hi ih =>
    choose a d hd he using fun j => (hf j).separate
    obtain ⟨c,p,hp,hv⟩ := hg.separate
    let K (j : Option I) : (X → ℝ) → ℝ := match j with
      | none => fun _ => 0
      | some l => fun z => -d l z / (a l:ℝ)
    have hK (j) : Allowed S (K j) := by
      cases j with
      | none => exact Allowed.zero S
      | some l => exact (hd l).neg.divided (a l)
    let ff (u : Option I) (j : I) (z : X → ℝ) := (a j:ℝ)*K u z+d j z
    let gg (u : Option I) (z : X → ℝ) := (c:ℝ)*K u z+p z
    have safe (z : X → ℝ) (t : ℝ) (ht : ∀ j, (a j:ℝ)*t+d j z ≤ 0) :
        0 ≤ (c:ℝ)*t + p z := by
      have hs : ∀ j, f j (Function.update z i t) ≤ 0 := by
        intro j
        rw [he,Function.update_self,(hd j).depends (offkey hi z t)]
        exact ht j
      have h := hb _ hs
      rw [hv,Function.update_self,hp.depends (offkey hi z t)] at h
      exact h
    choose B hk using fun u => ih (ff u) (fun j => ((hK u).mul (a j)).add (hd j))
      (g:=gg u) (((hK u).mul c).add hp) (fun z hz => safe z _ hz)
    choose val hl using fun u v => (hK u).rational v
    let lift (u : Option I) (v : X → ℚ) := Function.update v i (val u v)
    refine ⟨univ.biUnion (fun u => (B u).image (lift u)),?_⟩
    intro z hz
    obtain ⟨t,ht,hc,hs⟩ := finite_end (fun j => (a j:ℝ)) (fun j => d j z) c (p z) (z i)
      (fun j => by rw [← he];exact hz j) (safe z)
    have hm : ∃ u, t=K u z := by
      rcases ht with h|⟨j,h⟩
      · exact ⟨none,h⟩
      · exact ⟨some j,h⟩
    obtain ⟨u,hu⟩ := hm
    rw [hu] at hc hs
    obtain ⟨v,h1,h2,h3⟩ := hk u z hs
    have hlift (j : X) (hj : j ∈ S) : (lift u v j:ℝ)=(v j:ℝ) := by
      have hne : j≠i := fun e => hi (e ▸ hj)
      simp [lift,hne]
    have hout : (lift u v i:ℝ)=K u (fun s => v s) := by simp [lift,hl]
    refine ⟨lift u v,mem_biUnion.mpr ⟨u,mem_univ _,mem_image_of_mem _ h1⟩,?_,?_⟩
    · intro j
      rw [he,hout,(hd j).depends hlift]
      exact h2 j
    · rw [hv,hv z,hout,hp.depends hlift]
      exact h3.trans (add_le_add hc le_rfl)

theorem least (f : I → (X → ℝ) → ℝ)
    (hf : ∀ j, Allowed A (f j)) (hg : Allowed A g)
    (hb : ∀ z, (∀ j, f j z ≤ 0) → 0 ≤ g z)
    (he : ∃ z, ∀ j, f j z ≤ 0) :
    ∃ y : X → ℚ, (∀ j, f j (fun i => y i) ≤ 0) ∧
      ∀ z, (∀ j, f j z ≤ 0) → g (fun i => y i) ≤ g z := by
  obtain ⟨B,hB⟩ := choices f hf hg hb
  let P := B.filter (fun v => ∀ j, f j (fun i => v i) ≤ 0)
  have hp : P.Nonempty := by
    obtain ⟨z,hz⟩ := he
    obtain ⟨w,h1,h2,_⟩ := hB z hz
    exact ⟨w,mem_filter.mpr ⟨h1,h2⟩⟩
  obtain ⟨y,hy,hm⟩ := exists_min_image P (fun v => g (fun i => v i)) hp
  refine ⟨y,(mem_filter.mp hy).2,?_⟩
  intro z hz
  obtain ⟨w,h1,h2,h3⟩ := hB z hz
  exact (hm w (mem_filter.mpr ⟨h1,h2⟩)).trans h3

end
end R67.RationalLP
