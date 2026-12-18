import RP.SF18.Projected
namespace RSF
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

variable {Q : Finset (Finset V)} {D₀ : Finset D}

def freePart (g : Net V E D) (P F : Finset E) (J : Finset V) :
    Submodule Bit (Mask D) where
  carrier := {σ | ∀ d, g.target P F d = J → σ d = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy d hd => by rw [Pi.add_apply,hx d hd,hy d hd,add_zero]
  smul_mem' := fun a {x} hx d hd => by rw [Pi.smul_apply,hx d hd,smul_zero]

theorem outside_zone (hs : σ ∈ rows id (reached g P F T m Q)) (h : J ∉ Q) :
    ∀ d, g.target P F d = J → σ d = 0 := by
  have h' : rows id (reached g P F T m Q) ≤ freePart g P F J := by
    apply rows_le.mpr
    intro w hw d hd
    obtain ⟨_,r,_,U,_,rfl,hf⟩ := mem_filter.mp hw
    by_contra hn
    exact h (hf _ (owner_iff.mpr ⟨d,hn,hd⟩)).1
  exact h' hs

def allowed (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V)
    (m : Finset V → ℕ) :=
  T.filter fun r => 0 < count g P F r J ∧ count g P F r J ≤ m J

def Sample (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (m : Finset V → ℕ) (D₀ : Finset D) :=
  (∀ d ∈ D₀, g.target P F d = J) ∧ D₀.card ≤ m J ∧
    ∀ Q, ∀ σ ∈ rows id (reached g P F T m Q), (∀ d ∈ D₀, σ d = 0) →
      ∀ d, g.target P F d=J → σ d=0

include hc
theorem sample_each (J : Finset V) (m : Finset V → ℕ) :
    ∃ D₀, Sample g P F T J m D₀ := by
  rcases (allowed g P F T J m).eq_empty_or_nonempty with he|hn
  · refine ⟨∅,by simp,by simp,?_⟩
    intro Q σ hσ _
    have hs : rows id (reached g P F T m Q) ≤ freePart g P F J := by
      apply rows_le.mpr
      intro w hw d hd
      obtain ⟨_,r,hr,U,hu,rfl,hf⟩ := mem_filter.mp hw
      by_contra h0
      have hj : J ∈ owners g P F (word g U) := owner_iff.mpr ⟨d,h0,hd⟩
      have h1 : 0 < count g P F r J := card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,hj⟩⟩
      have hr' : r ∈ allowed g P F T J m := mem_filter.mpr ⟨hr,h1,(hf _ hj).2⟩
      rw [he] at hr'; contradiction
    exact hs hσ
  · obtain ⟨r,hr,hmin⟩ := exists_min_image _ finish hn
    obtain ⟨D₀,hD,hlen,hvalid⟩ := sample_names g P F r J
    obtain ⟨hr',_,hm⟩ := mem_filter.mp hr
    refine ⟨D₀,fun _ hd => (hD _ hd).1,hlen.trans hm,?_⟩
    intro Q σ hσ
    have hs : rows id (reached g P F T m Q) ≤ projected g P F r J := by
      apply rows_le.mpr
      intro w hw
      obtain ⟨_,q,hq,U,hu,rfl,hf⟩ := mem_filter.mp hw
      by_cases hj : J ∈ owners g P F (word g U)
      · have h1 : 0 < count g P F q J := card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,hj⟩⟩
        have hq' : q ∈ allowed g P F T J m := mem_filter.mpr ⟨hq,h1,(hf _ hj).2⟩
        exact project_word (hc.nested hr' hq (hmin q hq')).1 hu P F J
      · exact project_zero (fun d hd => by
          by_contra h
          exact hj (owner_iff.mpr ⟨d,h,hd⟩)) _
    exact hvalid _ (hs hσ)

omit hc in
theorem collection {d : Finset V → Finset D} (he : ∀ J, Sample g P F T J m (d J))
    (Q : Finset (Finset V)) :
    Port.Resolves (Q.biUnion d) (reached g P F T m Q) := by
  intro σ hs hzero
  funext i
  by_cases h : g.target P F i ∈ Q
  · exact (he _).2.2 Q σ hs (fun _ hv => hzero _
      (mem_biUnion.mpr ⟨_,h,hv⟩)) i rfl
  · exact outside_zone hs h i rfl

omit hc in
theorem coordinate_bound (h : Port.Resolves D₀ (reached g P F T m Q)) :
    dim (rows id (reached g P F T m Q)) ≤ D₀.card := by
  let z : Mask D →ₗ[Bit] (↥D₀ → Bit) := {
    toFun x d := x d.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hh : faithful z (rows id (reached g P F T m Q)) := by
    intro x hx h0
    exact h x hx (fun d hd => congrFun h0 ⟨d,hd⟩)
  rw [← dim_transport hh]
  have he := Submodule.finrank_le ((rows id (reached g P F T m Q)).map z)
  simpa [dim,Module.finrank_pi] using he

end Era
end
end RSF

