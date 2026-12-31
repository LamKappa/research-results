import RP.SF165.Ledger.Outside

namespace R65.Test
open R67 R67.Guard Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {v : E → Mask D}
    {u l : E × E} {e j : E} {a b d : D} {x y : Mask D} {J : Finset V}
    {R S : Finset D}
    (hm : g.Minimal P F) (hr : g.Routing P F v)

def cluster (g : Net V E D) (P F : Finset E) (v : E → Mask D)
    (a b : D) (x y : Mask D) (k : Subcase) :=
  (F ×ˢ F).filter fun u => Match F v a b x y u ∧ Zone g P F a b k u

def lengthOf (g : Net V E D) (P F : Finset E) (a : D) (u : E × E) :=
  (branch g P F a u.1).card

variable (he : g.target P F a = g.target P F b) {k : Subcase}
include hm hr he

theorem increasing (hk : k.2 ≠ true) (d : D) :
    forward (cluster g P F v a b x y k) (lengthOf g P F a) (extra v x y) d := by
  intro u hu l hl hz hd
  obtain ⟨hu,hx,_⟩ := (mem_filter.mp hu).2
  obtain ⟨hl,_,hy⟩ := (mem_filter.mp hl).2
  have h₀ := nested_of_size hm hr hu.first hu.positive hl.first hl.positive hz
  have hh : Disjoint (branch g P F a u.2) (branch g P F a l.1) :=
    (wings hm hr he hu (mem_filter.mpr ⟨hl.first,hl.positive⟩)).resolve_left
      (fun h => hk (hy.mp (h hx)))
  have hv := (description hm hr hu.first (g.owned hm hr hu.first hu.positive) d).mp hd.2.2
  exact ⟨hd.1,hd.2.1,(description hm hr hl.first (g.owned hm hr hl.first hl.positive) d).mpr
    (Guard.outside h₀ hh hv (outside_cross hm hr he hu hd))⟩

theorem decreasing (hk : k.2 = true) (d : D) :
    backward (cluster g P F v a b x y k) (lengthOf g P F a) (extra v x y) d := by
  intro u hu l hl hz hd
  obtain ⟨hu,_,hx⟩ := (mem_filter.mp hu).2
  obtain ⟨hl,hy,_⟩ := (mem_filter.mp hl).2
  have h₀ := nested_of_size hm hr hu.first hu.positive hl.first hl.positive hz
  have hh : branch g P F a l.2 ⊆ branch g P F a u.1 :=
    (wings hm hr he hl (mem_filter.mpr ⟨hu.first,hu.positive⟩)).resolve_right
      (fun h => disjoint_left.mp h hy (hx.mpr hk))
  have hv := (description hm hr hl.first (g.owned hm hr hl.first hl.positive) d).mp hd.2.2
  exact ⟨hd.1,hd.2.1,(description hm hr hu.first (g.owned hm hr hu.first hu.positive) d).mpr
    (Guard.inside h₀ hh hv (outside_cross hm hr he hl hd))⟩

omit hm hr he [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem never_extra (hu : Match F v a b x y u)
    (hx : covers x (v u.1)) (hy : covers y (v u.2))
    (h : ∀ d,¬extra v x y u d) : v u.1=x ∧ v u.2=y := by
  have h₁ : v u.1=x := by
    funext d
    rcases bit_cases (x d) with h₀|h₀
    · by_cases hv : v u.1 d = 0
      · exact hv.trans h₀.symm
      have hy' : y d ≠ 0 := fun hz => h _ ⟨h₀,hz,hv⟩
      have hc := congrFun hu.full d
      rw [Pi.add_apply,Pi.add_apply,(bit_cases _).resolve_left (hy _ hy'),
        (bit_cases _).resolve_left hy'] at hc
      exact add_right_cancel hc
    · exact ((bit_cases _).resolve_left (hx d (by rw [h₀];exact one_ne_zero))).trans h₀.symm
  have hh := hu.full
  rw [h₁] at hh
  exact ⟨h₁,add_left_cancel hh⟩

variable [DecidableEq D]
theorem four (x y : Mask D) :
    ∃ R : Finset D,R.card ≤ 4 ∧ ∀ u,Match F v a b x y u →
      agrees R (v u.1) x → ∀ d,¬extra v x y u d := by
  let test (k : Subcase) (R : Finset D) := ∀ u ∈ cluster g P F v a b x y k,
    agrees R (v u.1) x → ∀ d,¬extra v x y u d
  have hx (k : Subcase) : ∃ R,R.card ≤ 1 ∧ test k R := by
    let S := cluster g P F v a b x y k
    by_cases hk : k.2 = true
    · obtain ⟨R,hR,hh⟩ := opposite_direction S (lengthOf g P F a) (extra v x y)
      exact ⟨R,hR,fun u hu ht d => hh u hu
        (fun j hj h => h.2.2 ((ht j hj).trans h.1)) d (decreasing hm hr he hk d)⟩
    obtain ⟨R,hR,hh⟩ := one_direction S (lengthOf g P F a) (extra v x y)
    exact ⟨R,hR,fun u hu ht d => hh u hu
      (fun j hj h => h.2.2 ((ht j hj).trans h.1)) d (increasing hm hr he hk d)⟩
  obtain ⟨R,hR,hf⟩ := Guard.combine test 1 hx
  refine ⟨R,hR.trans (by decide),?_⟩
  intro u hu h
  obtain ⟨k,hk⟩ := categorized hm hr he hu
  obtain ⟨S,hs,hk'⟩ := hf k
  exact hk' _ (mem_filter.mpr ⟨mem_product.mpr ⟨hu.first,hu.second⟩,hu,hk⟩) (restrict h hs)

end
end R65.Test
