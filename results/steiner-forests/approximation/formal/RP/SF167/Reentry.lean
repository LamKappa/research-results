import RP.SF167.Visitation
/-! A charged edge can be reached in the original residual metric
even when an optional name leaves the active block and reenters it. -/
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

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}


def sector (J : Finset V) (I : Finset (Mask D)) (U : Finset V) (x : V) :=
  U ∩ g.block (P ∪ a.inner J I) x

omit [DecidableEq D] in
theorem inside_sector (hx : x ∈ U) (J : Finset V) (I : Finset (Mask D)) :
    x ∈ a.sector J I U x := mem_inter.mpr ⟨hx,g.block_self _ _⟩

omit [DecidableEq D] in
theorem closed_sector (hr : r ∈ T) (hu : U ∈ g.active r.old) (x : V)
    (J : Finset V) (I : Finset (Mask D)) :
    g.closed P (Net.tag (a.sector J I U x)) := by
  intro e he
  apply Net.tagged.mpr
  simp only [sector,mem_inter]
  exact and_congr (Net.tagged.mp (a.locked hr hu e he)) (Net.tagged.mp
    (g.const_part (g.mem_parts _ x) e (mem_union_left _ he)))

variable {v y' : V}
omit [DecidableEq D] in
theorem sees (hf : a.frames J I H) (hs : g.width H (Net.tag U) ≤ 1)
    (ha : ∀ w ∈ U,a.purse J I H w < radius*g.publicTime P h i)
    (hx : a.admitsSide i x) (hi : i ∈ I) (hy : y ∈ U)
    (hw : (prepaid g P).within x y ((radius+2*Sweep.reach)*g.publicTime P h i))
    (he : e ∈ tree g P F J) (hg : g.jump (Net.tag (a.sector J I U y)) e ≠ 0) :
    e ∈ a.inner J I ∧ g.jump (Net.tag U) e ≠ 0 ∧
      (g.ends e).1 ∈ g.block (P ∪ a.inner J I) y := by
  let M := P ∪ a.inner J I
  let S := a.sector J I U y
  obtain ⟨v,hv,hve⟩ : ∃ v ∈ S, g.edgeEnd e v := by
    by_cases ht : (g.ends e).1 ∈ S
    · exact ⟨_,ht,Or.inl rfl⟩
    by_cases ht' : (g.ends e).2 ∈ S
    · exact ⟨_,ht',Or.inr rfl⟩
    exact (hg (by change g.jump (Net.tag S) e=0; simp [Net.jump,Net.tag,ht,ht'])).elim
  obtain ⟨hu',hm⟩ := mem_inter.mp hv
  have h₁ : e ∈ a.inner J I := by
    by_contra hn
    have hd := a.short_walk hf hs hy hu' (g.walk_symm (g.in_block.mp hm)) ha
    have hc : a.touched J i e := by
      refine ⟨he,x,v,hx,hve,(hw.trans hd).mono ?_⟩
      exact le_of_eq (by unfold window;ring)
    have hb := (a.visible_length J hi hc he hn).trans (a.long_claim hve he hn H)
    exact (ha v hu').not_ge ((mul_le_mul_of_nonneg_right inside_window (g.public_nn ..)).trans hb)
  have h₂ := Net.tagged.mp (g.const_part (g.mem_parts M y) e (mem_union_right _ h₁))
  have h₃ : (g.ends e).1 ∈ g.block M y := by
    rcases hve with rfl|rfl
    · exact hm
    exact h₂.mpr hm
  refine ⟨h₁,?_,h₃⟩
  intro hz
  apply hg
  apply sub_eq_zero.mpr
  apply Net.tagged.mpr
  simp only [sector,mem_inter]
  exact and_congr (Net.tagged.mp (sub_eq_zero.mp hz)) h₂

end Docket
end Era
end
end R67
