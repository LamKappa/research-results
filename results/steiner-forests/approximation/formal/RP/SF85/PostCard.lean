import RP.SF85.ProtectedArc
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


theorem shorter_sample (g : Net V E D) (P F : Finset E) (r : Era V E)
    (J : Finset V) (ha : 0 < count g P F r J) :
    ∃ D₀ : Finset D, (∀ d ∈ D₀, g.target P F d = J ∧ waits g r d) ∧
      D₀.card + 1 ≤ count g P F r J ∧
      ∀ σ ∈ projected g P F r J, (∀ d ∈ D₀, σ d = 0) →
        ∀ d, g.target P F d=J → σ d=0 := by
  let N := (univ : Finset D).filter (fun d => g.target P F d=J ∧ waits g r d)
  let B := traffic g P F r J
  let z := oldNames g r
  have hn (d : D) (hd : d ∈ N) : (z.ends d).1 ∈ B ∧ (z.ends d).2 ∈ B := by
    obtain ⟨_,he,hw⟩ := mem_filter.mp hd
    exact ⟨owner_row.mpr ⟨d,he,hw,mem_insert_self _ _⟩,
      owner_row.mpr ⟨d,he,hw,mem_insert_of_mem (mem_singleton_self _)⟩⟩
  obtain ⟨D₀,hs,hcover,hcard⟩ := z.supplement ∅ hn
  refine ⟨D₀,fun _ hd => (mem_filter.mp (hs hd)).2,?_,?_⟩
  · have hb : B.Nonempty := card_pos.mp ha
    have hv : 1 ≤ z.spread (∅ ∪ D₀) B := card_pos.mpr (hb.image _)
    exact (Nat.add_le_add_left hv _).trans ((hcard B (Subset.refl _)).trans card_image_le)
  · intro σ hσ h0 d he
    obtain ⟨c,hc,hv⟩ := hσ
    rw [hv d he]
    apply sub_eq_zero.mpr
    by_cases hw : g.walk r.old (g.ask d).1 (g.ask d).2
    · exact g.walk_const hw hc
    obtain ⟨l,hl⟩ := lift_potential hc
    have hcl : z.closed D₀ l := by
      intro i hi
      have h1 := (mem_filter.mp (hs hi)).2.1
      have h2 := (hv i h1).symm.trans (h0 _ hi)
      change l (g.block r.old (g.ask i).1) = l (g.block r.old (g.ask i).2)
      rw [hl,hl]
      exact sub_eq_zero.mp h2
    have hreach := hcover d (mem_filter.mpr ⟨mem_univ _,he,hw⟩)
    rw [empty_union] at hreach
    rw [← hl,← hl (g.ask d).2]
    exact z.walk_const hreach hcl


variable {A : Finset (Mask D)} {n : ℕ}

def involvedAt (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (n : ℕ) (σ : Mask D) : Prop :=
  ∃ r ∈ T, ∃ U ∈ traffic g P F r J, word g U=σ ∧ count g P F r J≤n

include hc
theorem contact_cover (hc' : ∀ σ ∈ A,involvedAt g P F T J n σ) :
    ∃ H : Finset D, H.card ≤ n-1 ∧ ∀ σ ∈ A, ∃ d ∈ H, σ d ≠ 0 := by
  rcases A.eq_empty_or_nonempty with he|hn
  · exact ⟨∅,by simp,by simp [he]⟩
  obtain ⟨σ,hσ⟩ := hn
  obtain ⟨v,hv,U,hu,_,h₁⟩ := hc' _ hσ
  let R := T.filter (fun r => 0 < count g P F r J ∧ count g P F r J ≤ n)
  have hx : v ∈ R := mem_filter.mpr ⟨hv,card_pos.mpr ⟨U,hu⟩,h₁⟩
  obtain ⟨r,hr,hl⟩ := exists_min_image R finish ⟨v,hx⟩
  obtain ⟨hr',hr₀,hr₁⟩ := mem_filter.mp hr
  obtain ⟨H,_,hm,hH⟩ := shorter_sample g P F r J hr₀
  refine ⟨H,by omega,?_⟩
  intro i hi
  obtain ⟨q,hq,W,hw,rfl,h'⟩ := hc' _ hi
  obtain ⟨hW,hJ⟩ := mem_filter.mp hw
  have h₂ := hl q (mem_filter.mpr ⟨hq,card_pos.mpr ⟨W,hw⟩,h'⟩)
  by_contra! hno
  obtain ⟨d,hd,ht⟩ := owner_iff.mp hJ
  exact hd (hH _ (project_word (hc.nested hr' hq h₂).1 hW P F J) hno _ ht)

theorem earlier_narrow (hh : g.Progress P g.cost h) (hn : ∀ i ∈ A, 1 < g.x P h i)
    (hc' : ∀ σ ∈ A,involvedAt g P F T J n σ) : A.card ≤ n-1 := by
  obtain ⟨H,hb,hH⟩ := contact_cover hc hc'
  have hv (σ) (hσ : σ ∈ A) : σ ∈ g.labels P h := by
    obtain ⟨r,hr,U,hu,rfl,_⟩ := hc' _ hσ
    exact appears_public hc hr (mem_filter.mp hu).1
  have hsel (i : ↥A) : ∃ d : ↥H, i.val d.val ≠ 0 := by
    obtain ⟨d,hd,hn⟩ := hH _ i.property
    exact ⟨⟨d,hd⟩,hn⟩
  choose f hf using hsel
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply Net.exclusive hh (hv _ i.property) (hv _ j.property)
      (hn _ i.property) (hn _ j.property) (hf i)
    rw [he];exact hf j
  have hs := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hs
  exact hs.trans hb

end Era
end
end R85
