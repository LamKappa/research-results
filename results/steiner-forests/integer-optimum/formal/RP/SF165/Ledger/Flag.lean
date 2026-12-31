import RP.SF165.Ledger.TestTwo

/-! If both prescribed directions have a common anchor b, the b-end lying
on the first shore is fixed along the whole chain. Hence only two
subcases are required for the exterior tests. -/
namespace R65.Test
open R67 R67.Guard Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {v : E → Mask D}
    {u l : E × E} {e j : E} {a b d : D} {x y : Mask D} {J : Finset V}
    {R S : Finset D}
    (hm : g.Minimal P F) (hr : g.Routing P F v)


omit [Fintype V] [DecidableEq V] in
theorem same_tip {L W : Finset V} {a b : V} (hs : L ⊆ W)
    (hl : across L a b) (hw : across W a b) : (a ∈ L ↔ a ∈ W) ∧ (b ∈ L ↔ b ∈ W) := by
  have h₁ : a ∈ L → a ∈ W := fun h => hs h
  have h₂ : b ∈ L → b ∈ W := fun h => hs h
  unfold across at *
  tauto

include hm hr in
theorem constant_tip (he : e ∈ line F v a) (hj : j ∈ line F v a)
    (he' : v e b ≠ 0) (hj' : v j b ≠ 0) (p : Bool) :
    tip g b p ∈ branch g P F a e ↔ tip g b p ∈ branch g P F a j := by
  obtain ⟨he,ha⟩ := mem_filter.mp he
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  have hl := (description hm hr he (g.owned hm hr he ha) _).mp he'
  have hw := (description hm hr hj (g.owned hm hr hj hb) _).mp hj'
  rcases comparable hm hr he ha hj hb with h|h
  · cases p
    · exact (same_tip h hl hw).2
    · exact (same_tip h hl hw).1
  · cases p
    · exact (same_tip h hw hl).2.symm
    · exact (same_tip h hw hl).1.symm

variable (het : g.target P F a = g.target P F b)
include hm hr het

theorem flags (x y : Mask D) :
    ∃ k : Bool → Subcase,∀ u,Match F v a b x y u → v u.1 b ≠ 0 →
      ∃ p,Zone g P F a b (k p) u := by
  by_cases he : ∃ e ∈ line F v a, v e b ≠ 0
  · obtain ⟨e,he,he'⟩ := he
    refine ⟨fun p => (p,decide (tip g b p ∈ branch g P F a e)),?_⟩
    intro u hu hb
    obtain ⟨k,hk,_⟩ := categorized hm hr het hu
    exact ⟨k.1,hk,(constant_tip hm hr
      (mem_filter.mpr ⟨hu.first,hu.positive⟩) he hb he' k.1).trans decide_eq_true_iff.symm⟩
  exact ⟨fun _ => (false,false),fun u hu hb =>
    (he ⟨_,mem_filter.mpr ⟨hu.first,hu.positive⟩,hb⟩).elim⟩

variable [DecidableEq D]
omit [DecidableEq D] in
theorem one (x y : Mask D) (k : Subcase) :
    ∃ R : Finset D,R.card ≤ 1 ∧ ∀ u ∈ cluster g P F v a b x y k,
      agrees R (v u.1) x → ∀ d,¬extra v x y u d := by
  let S := cluster g P F v a b x y k
  by_cases hk : k.2 = true
  · obtain ⟨R,hR,hh⟩ := opposite_direction S (lengthOf g P F a) (extra v x y)
    exact ⟨R,hR,fun u hu ht d => hh u hu
      (fun j hj h => h.2.2 ((ht j hj).trans h.1)) d (decreasing hm hr het hk d)⟩
  obtain ⟨R,hR,hh⟩ := one_direction S (lengthOf g P F a) (extra v x y)
  exact ⟨R,hR,fun u hu ht d => hh u hu
    (fun j hj h => h.2.2 ((ht j hj).trans h.1)) d (increasing hm hr het hk d)⟩

theorem shared (x y : Mask D) :
    ∃ R : Finset D,R.card ≤ 2 ∧ ∀ u,Match F v a b x y u → v u.1 b ≠ 0 →
      agrees R (v u.1) x → ∀ d,¬extra v x y u d := by
  obtain ⟨k,hk⟩ := flags hm hr het x y
  let test (p : Bool) (R : Finset D) := ∀ u ∈ cluster g P F v a b x y (k p),
    agrees R (v u.1) x → ∀ d,¬extra v x y u d
  obtain ⟨R,hR,hf⟩ := Guard.combine test 1 (fun p => one hm hr het x y (k p))
  refine ⟨R,hR.trans (by decide),?_⟩
  intro u hu hb hx
  obtain ⟨p,hp⟩ := hk _ hu hb
  obtain ⟨S,hs,hk'⟩ := hf p
  exact hk' _ (mem_filter.mpr ⟨mem_product.mpr ⟨hu.first,hu.second⟩,hu,hp⟩) (restrict hx hs)

end
end R65.Test
