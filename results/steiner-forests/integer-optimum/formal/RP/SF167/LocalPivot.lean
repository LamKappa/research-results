import RP.SF167.VarRegular
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}
def timely (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (m : Finset V → ℕ)
    (J : Finset V) (i : Mask D) : Prop :=
  ∃ r ∈ T,∃ U ∈ g.active r.old,word g U=i ∧ count g P F r J ≤ m J
def covers (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (m : Finset V → ℕ)
    (i : Mask D) :=
  ∀ J ∈ owners g P F i,timely g P F T m J i

theorem active_at (hj : J ∈ owners g P F (word g U)) (hu : U ∈ g.active r.old) :
    0 < count g P F r J := card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,hj⟩⟩

theorem covered (hi : i ∈ reached g P F T m Q) : covers g P F T m i := by
  obtain ⟨_,r,hr,U,hu,rfl,hf⟩ := mem_filter.mp hi
  exact fun J hj => ⟨r,hr,U,hu,rfl,(hf _ hj).2⟩

def present (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (m : Finset V → ℕ)
    (J : Finset V) :=
  univ.filter fun i => J ∈ owners g P F i → timely g P F T m J i

structure Pivot (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (m : Finset V → ℕ) (J : Finset V) (R : Finset D) : Prop where
  owns : ∀ d ∈ R,g.target P F d=J
  length : R.card ≤ m J
  detects : ∀ i ∈ rows id (present g P F T m J), (∀ d ∈ R,i d=0) →
    ∀ d,g.target P F d=J → i d=0

theorem choose_pivot (hc : ActualClock g P F h Y T) (J : Finset V) (m : Finset V → ℕ) :
    ∃ R,Pivot g P F T m J R := by
  rcases (allowed g P F T J m).eq_empty_or_nonempty with he|hn
  · refine ⟨∅,by simp,by simp,?_⟩
    intro σ hσ _
    have hs : rows id (present g P F T m J) ≤ freePart g P F J := by
      apply rows_le.mpr
      intro i hi d hd
      by_contra hw
      have hj := owner_iff.mpr (show ∃ x,i x ≠ 0 ∧ g.target P F x=J from ⟨d,hw,hd⟩)
      obtain ⟨r,hr,U,hu,rfl,hm⟩ := (mem_filter.mp hi).2 hj
      have h' : r ∈ allowed g P F T J m := mem_filter.mpr ⟨hr,active_at hj hu,hm⟩
      rw [he] at h';contradiction
    exact hs hσ
  obtain ⟨r,hr,hmin⟩ := exists_min_image _ finish hn
  obtain ⟨D₀,hD,hlen,hvalid⟩ := sample_names g P F r J
  obtain ⟨hr',_,hm⟩ := mem_filter.mp hr
  refine ⟨D₀,fun _ hd => (hD _ hd).1,hlen.trans hm,?_⟩
  intro σ hσ
  have hs : rows id (present g P F T m J) ≤ projected g P F r J := by
    apply rows_le.mpr
    intro i hi
    by_cases hj : J ∈ owners g P F i
    · obtain ⟨q,hq,U,hu,rfl,hf⟩ := (mem_filter.mp hi).2 hj
      have h0 : q ∈ allowed g P F T J m := mem_filter.mpr ⟨hq,active_at hj hu,hf⟩
      exact project_word (hc.nested hr' hq (hmin q h0)).1 hu P F J
    exact project_zero (fun d hd => by
      by_contra h
      exact hj (owner_iff.mpr ⟨d,h,hd⟩)) _
  exact hvalid _ (hs hσ)

theorem Pivot.witness (hp : Pivot g P F T m J R) (hj : J ∈ owners g P F i)
    (he : timely g P F T m J i) : ∃ d ∈ R,i d ≠ 0 := by
  obtain ⟨d,hd,hd'⟩ := owner_iff.mp hj
  have hi : i ∈ present g P F T m J := mem_filter.mpr ⟨mem_univ _,fun _ => he⟩
  by_contra! hn
  exact hd (hp.detects i (row_mem id hi) hn d hd')

theorem Pivot.old (hp : Pivot g P F T m J R) : Sample g P F T J m R :=
  ⟨hp.owns,hp.length,fun _ x hx => hp.detects x (rows_mono id (fun _ hj =>
    mem_filter.mpr ⟨mem_univ _,fun he => covered hj _ he⟩) hx)⟩

end Season
end Era
end
end R67
