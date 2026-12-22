import RP.SF167.Columns

namespace R67.Guard
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
  [DecidableEq D] [Fintype D] {g : Net V E D} {P F : Finset E}
  {v : E → Mask D} {r : E} {S : Finset (Mask D)}

/-- At most the dimension of the requested directions in columns. Each
column uses only guard names. One and the same physical union saves a
real side at every unrequested double crossing. -/
theorem measured (hm : g.Minimal P F) (hr : g.Routing P F v)
    (ht : r ∈ F) (hs : targets v F r S) {Q : Finset D}
    (hq : faithful (clip Q) (Space (v r) S)) :
    ∃ (R : Finset D) (b : Bid E D),
       Q ⊆ R ∧ R.card ≤ Q.card+18*S.card ∧ b.claim = insert (v r) S ∧
       b.masks.card ≤ dim (Space (v r) S) ∧ Bid.certified g P b ∧
       (∀ z ∈ b.masks, ∀ d ∉ R, z d = 0) ∧ b.buy ⊆ pool R F v ∧
       ∀ i ∈ F, ∀ j ∈ F, v i+v j=v r →
         (i ∈ b.buy ∨ j ∈ b.buy) ∧
         (i ∈ b.buy → j ∈ b.buy → matchLabel (v r) S (v i)) := by
  obtain ⟨R,hsub,hc,G,_,hf,ha⟩ := shadow hm hr ht hs hq
  let L := (rows (clip R ∘ v) G).mkQ.comp (clip R)
  obtain ⟨f,hf',hz⟩ := finite_image (L:=L) hf
  let b := purchase F v f (insert (v r) S)
  have hq' : faithful f (rows id (insert (v r) S)) := by
    rw [rows_insert]; exact hf'
  have hi {x : Mask D} (h : clip R x = 0) : f x = 0 :=
    hz _ (by unfold L;rw [LinearMap.comp_apply,h,map_zero])
  refine ⟨R,b,hsub,hc,rfl,(width_bound ..).trans_eq (Fintype.card_fin _),
    certifies hr hq',?_,?_,?_⟩
  · intro z h d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have he : clip R (single d) = 0 := by
      funext e
      by_cases ho : e=d
      · simp [clip,ho,hd]
      simp [clip,single,ho]
    exact congrFun (hi he) i
  · intro e he
    have hh : e ∈ F ∧ f (v e) ≠ 0 := mem_filter.mp he
    exact in_pool.mpr ⟨hh.1,fun hx => hh.2 (hi hx)⟩
  intro i hi' j hj he
  have hl : f (v i) + f (v j) ≠ 0 := by
    rw [← map_add,he]
    exact fun hx => g.min_used hm hr ht (hf' _
      ((show one (v r) ≤ Space (v r) S from le_sup_left) (one_mem _)) hx)
  constructor
  · by_cases h' : f (v i)=0
    · exact .inr (mem_filter.mpr ⟨hj,fun h => hl (by rw [h',h,zero_add])⟩)
    exact .inl (mem_filter.mpr ⟨hi',h'⟩)
  intro h₁ h₂
  rcases ha i hi' j hj he with hm|hm|hm
  · exact ((mem_filter.mp h₁).2 (hz _ hm)).elim
  · exact ((mem_filter.mp h₂).2 (hz _ hm)).elim
  exact hm

end
end R67.Guard
