import RP.SF167.ShortStay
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

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}


theorem coalesce (hs : r.old ⊆ q.old) (h : count g P F r J ≤ 3)
    (h₁ : ¬0 < count g P F q J) (hv : post g r v ∈ traffic g P F r J)
    (hv' : post g r v' ∈ traffic g P F r J) : post g q v=post g q v' := by
  obtain ⟨d,hd,hw,hu⟩ := owner_row.mp hv
  obtain ⟨e,he,hw',hu'⟩ := owner_row.mp hv'
  have h₀ : ¬waits g q d := fun ht => h₁ (occupied_iff.mpr ⟨_,hd,ht⟩)
  have h₂ : ¬waits g q e := fun ht => h₁ (occupied_iff.mpr ⟨_,he,ht⟩)
  obtain ⟨B,hB,hB'⟩ := common_point h hd hw he hw'
  obtain ⟨x,hx⟩ := g.nonempty_part (parent_part (at_site hw hB).1)
  exact ((merge_at hs hu (post_mem ..) h₀).trans (merge_at hs hB hx h₀).symm).trans
    ((merge_at hs hB' hx h₂).trans (merge_at hs hu' (post_mem ..) h₂).symm)

theorem add_third (h : count g P F r J ≤ 3)
    (hd : g.target P F d=J) (hw : waits g r d) :
    ∃ v,post g r v ∈ traffic g P F r J ∧
      traffic g P F r J ⊆ insert (post g r v) (positions g r d) := by
  have hp : positions g r d ⊆ traffic g P F r J :=
    hd ▸ positions_of_demand (P:=P) (F:=F) hw
  by_cases hh : traffic g P F r J ⊆ positions g r d
  · exact ⟨(g.ask d).1,hp (mem_insert_self ..),hh.trans (subset_insert _ _)⟩
  obtain ⟨U,hu,he⟩ := not_subset.mp hh
  obtain ⟨v,hv⟩ := g.nonempty_part (parent_part (mem_filter.mp hu).1)
  refine ⟨v,?_,?_⟩ <;> rw [in_post (mem_filter.mp hu).1 hv]
  · exact hu
  have hc : (insert U (positions g r d)).card=3 := by
    rw [card_insert_of_notMem he,two_positions hw]
  exact (eq_of_subset_of_card_le (insert_subset hu hp) (h.trans_eq hc.symm)).symm.subset

theorem three_later (hs : r.old ⊆ q.old)
    (hp : traffic g P F r J ⊆ insert (post g r v) (positions g r d)) :
    traffic g P F q J ⊆ insert (post g q v) (positions g q d) := by
  intro U hu
  obtain ⟨e,he,hw,he'⟩ := owner_row.mp hu
  obtain ⟨B,hB,hsub⟩ := has_prior hs he'
  have h' : B ∈ traffic g P F r J := owner_row.mpr ⟨e,he,prior_wait hs hw,hB⟩
  rcases mem_insert.mp (hp h') with hb|hb
  · subst B
    exact mem_insert.mpr (.inl (in_post (mem_filter.mp hu).1 (hsub (post_mem ..))).symm)
  obtain ⟨x,hx⟩ := g.nonempty_part (parent_part (mem_filter.mp h').1)
  have h₁ := into_pair hs hb hx
  rw [in_post (mem_filter.mp hu).1 (hsub hx)] at h₁
  exact mem_insert_of_mem h₁

def atMost (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) (n : ℕ) :=
  0 < count g P F r J ∧ count g P F r J ≤ n

def follows (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (p : Bool → V) : Prop :=
  (∀ r ∈ T,atMost g P F r J 3 →
       (∀ i,post g r (p i) ∈ traffic g P F r J) ∧ post g r (p false)≠post g r (p true)) ∧
  (∀ q ∈ T,age g P F T J < q.finish → ∀ i j,post g q (p i)=post g q (p j))

def strikes (g : Net V E D) (r : Era V E) (U : Finset V) (p : Bool → V) :=
  ∃ j,post g r (p j)=U

theorem both_present (hp : follows g P F T J p₀) (hr : r ∈ T)
    (hu : U ∈ traffic g P F r J) (hn : count g P F r J = 2) :
    strikes g r U p₀ := by
  obtain ⟨he,hne⟩ := hp.1 r hr (by unfold atMost;omega)
  have hs : {post g r (p₀ false),post g r (p₀ true)} ⊆ traffic g P F r J :=
    insert_subset (he _) (singleton_subset_iff.mpr (he _))
  have hh := eq_of_subset_of_card_le hs (by simp [hne,show (traffic g P F r J).card=2 from hn])
  rw [←hh] at hu
  rcases mem_insert.mp hu with h|h
  · exact ⟨false,h.symm⟩
  exact ⟨true,(mem_singleton.mp h).symm⟩
end Tracks
end Season
end Era
end
end R67
