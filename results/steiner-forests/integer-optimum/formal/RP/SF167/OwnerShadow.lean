import RP.SF167.RankComparison

namespace R67.Guard
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
  [DecidableEq D] [Fintype D] {g : Net V E D} {P F : Finset E}
  {v : E → Mask D} {r i j : E} {S : Finset (Mask D)}
  (hm : g.Minimal P F) (hr : g.Routing P F v) (ht : r ∈ F)
include hm hr ht

omit [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem pair_owner (hi : i ∈ F) (hj : j ∈ F) (hh : v i + v j=v r) :
    g.owner P F i = g.owner P F r := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (g.min_used hm hr ht)
  change v r a ≠ 0 at ha
  obtain ⟨b,hb⟩ := Function.ne_iff.mp (g.min_used hm hr hi)
  change v i b ≠ 0 at hb
  by_cases hn : v i a=0
  · have hz : v j a ≠ 0 := by
      have he := congrFun hh a
      rw [Pi.add_apply,hn,zero_add] at he
      exact he.symm ▸ ha
    by_cases hu : v r b=0
    · have hv : v j b ≠ 0 := by
        intro h
        have he := congrFun hh b
        rw [Pi.add_apply,h,add_zero,hu] at he
        exact hb he
      exact (g.owned hm hr hi hb).symm.trans ((g.owned hm hr hj hv).trans
        ((g.owned hm hr hj hz).symm.trans (g.owned hm hr ht ha)))
    exact (g.owned hm hr hi hb).symm.trans (g.owned hm hr ht hu)
  exact (g.owned hm hr hi hn).symm.trans (g.owned hm hr ht ha)

omit [DecidableEq D] [Fintype D] in
theorem same_tree (hs : targets v F r S) :
    ∀ x ∈ Space (v r) S, g.isolate P F (g.owner P F r) x = x := by
  let L := g.isolate P F (g.owner P F r)
  have hh : Space (v r) S ≤ (L-LinearMap.id).ker := by
    rw [←space_eq,protectedSpace]
    apply rows_le.mpr
    intro z hz
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    change g.isolate P F (g.owner P F r) z = z
    rcases mem_insert.mp hz with h|h
    · rw [h,g.isolate_row hm hr ht,ite_eq_left rfl]
    obtain ⟨_,_,⟨i,hi,he⟩,⟨j,hj,hj'⟩⟩ := hs _ h
    have hp : v i+v j=v r := by rw [he,hj',add_comm,sub_add_cancel]
    rw [← he,g.isolate_row hm hr hi,ite_eq_left (pair_owner hm hr ht hi hj hp)]
  intro x hx
  exact sub_eq_zero.mp (hh hx)

theorem one_tree (hs : targets v F r S) {Q : Finset D}
    (hq : faithful (clip Q) (Space (v r) S)) :
    ∃ (R : Finset D) (b : Bid E D),
       Q ⊆ R ∧ R.card ≤ Q.card+18*S.card ∧ b.claim = insert (v r) S ∧
       Bid.certified g P b ∧ b.buy ⊆ pool R F v ∧
       (∀ e ∈ b.buy, g.owner P F e = g.owner P F r) ∧
       ∀ i ∈ F, ∀ j ∈ F, v i+v j=v r →
         (i ∈ b.buy ∨ j ∈ b.buy) ∧
         (i ∈ b.buy → j ∈ b.buy → matchLabel (v r) S (v i)) := by
  obtain ⟨R,hsub,hc,G,_,hf,ha⟩ := shadow hm hr ht hs hq
  let L := (rows (clip R ∘ v) G).mkQ.comp (clip R)
  let R₀ := g.isolate P F (g.owner P F r)
  have he : faithful (L.comp R₀) (Space (v r) S) := by
    intro x hx hu
    have ht' : R₀ x = x := same_tree hm hr ht hs _ hx
    rw [LinearMap.comp_apply,ht'] at hu
    exact hf _ hx hu
  obtain ⟨f,hf',hz⟩ := finite_image he
  let b := purchase F v f (insert (v r) S)
  have hq' : faithful f (rows id (insert (v r) S)) := by rw [rows_insert];exact hf'
  have actual (e) (h : e ∈ b.buy) : e ∈ pool R F v ∧ g.owner P F e = g.owner P F r := by
    have hh : e ∈ F ∧ f (v e) ≠ 0 := mem_filter.mp h
    have hu : R₀ (v e) ≠ 0 := by
      intro hn
      exact hh.2 (hz _ (by rw [LinearMap.comp_apply,hn,map_zero]))
    have het := g.isolate_row hm hr hh.1 (g.owner P F r)
    change R₀ (v e) = _ at het
    split at het
    next h' =>
      refine ⟨in_pool.mpr ⟨hh.1,?_⟩,h'⟩
      intro hh'
      exact hh.2 (hz _ (by rw [LinearMap.comp_apply,het]; unfold L;rw [LinearMap.comp_apply,hh',map_zero]))
    exact (hu het).elim
  refine ⟨R,b,hsub,hc,rfl,certifies hr hq',fun _ h => (actual _ h).1,fun _ h => (actual _ h).2,?_⟩
  intro i hi j hj hj'
  have hl : f (v i)+f (v j) ≠ 0 := by
    rw [←map_add,hj']
    exact fun h => g.min_used hm hr ht (hf' _ ((show one (v r) ≤ Space (v r) S from
      le_sup_left) (one_mem _)) h)
  constructor
  · by_cases h : f (v i)=0
    · exact .inr (mem_filter.mpr ⟨hj,fun hx => hl (by rw [h,hx,zero_add])⟩)
    exact .inl (mem_filter.mpr ⟨hi,h⟩)
  intro h₁ h₂
  have hh (e) (hh : e ∈ b.buy) : L (v e) ≠ 0 := by
    intro hm'
    have hx := actual _ hh
    apply (mem_filter.mp hh).2
    apply hz
    rw [LinearMap.comp_apply]
    change L (g.isolate P F (g.owner P F r) (v e)) = 0
    rw [g.isolate_row hm hr (in_pool.mp hx.1).1,ite_eq_left hx.2]
    exact hm'
  exact ((ha _ hi _ hj hj').resolve_left (hh i h₁)).resolve_left (hh j h₂)

end
end R67.Guard
