import RP.SF167.VoucherTypes
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

variable {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)


theorem tilt_bounds (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) (i : Mask D) :
    0 ≤ extras g P F h T s b i ∧ extras g P F h T s b i ≤ b.1.len := by
  rcases at_tilt g P F h T s b with ⟨hp,hp'⟩
  unfold extras
  split
  · exact ⟨(mul_pos hp b.1.pos).le,mul_le_of_le_one_left b.1.pos.le hp'⟩
  exact ⟨le_rfl,b.1.pos.le⟩

include hc hh hf hs in
theorem booked : Plan g P F h T s (extras g P F h T s) := by
  refine ⟨fun b _ i => (tilt_bounds _ _ _ _ _ _ _ _).1,
    fun b _ i => (tilt_bounds _ _ _ _ _ _ _ _).2,?_,?_,
    fun _ _ hb L => split_budget hb L,?_,?_,?_⟩
  · intro b _ j hx
    have hy := pay_iff.mp hx
    obtain ⟨_,_,_,_,hj,_⟩ := source_name hc hy
    exact ⟨hj,hy.1⟩
  · intro b hb i
    refine le_antisymm (le_of_not_gt ?_) (tilt_bounds _ _ _ _ _ _ _ _).1
    intro hp
    obtain ⟨_,_,_,h₁|h₂⟩ := pay_iff.mp hp
    · exact disjoint_left.mp g.never_both hb h₁.1
    have hw : g.width F (Net.tag b.2) = 1 := Net.onlyOne_iff.mp (mem_filter.mp hb).2
    exact (by decide : (1:ℕ) ≠ 2) (hw.symm.trans h₂.1)
  · intro b hb hn i
    rw [extras,portion,ite_eq_left hb,ite_eq_right hn]
    split
    · exact le_of_eq (by ring)
    exact div_nonneg (mul_nonneg (by norm_num) b.1.pos.le) (by norm_num)
  · rintro j b hb hp i d hj hd ⟨u,_,hx⟩
    obtain ⟨J,_,hJ,_,_,he|⟨hv,he⟩⟩ := source_name hc (pay_iff.mp hx)
    · subst i
      exact same_last hc hh hf hs hJ.1 hb hp hd hj
    exact (pair_avoids hc hh hf he hJ.1 hv hb hp hd hj).elim
  rintro i ⟨b,_,hx⟩
  obtain ⟨J,ho,hJ,he,_⟩ := source_name hc (pay_iff.mp hx)
  obtain ⟨d,hd⟩ := last_named hJ.1
  refine ⟨d,?_,fun b hb h' => mentions_last hc hf hs hb (pay_iff.mp h') ho hd⟩
  rw [Net.death,use_name hc hh,(last_iff.mp hd).2]
  exact he

include hc hh hf hs in
theorem actual_removal [Nonempty D] (hp : (g.labels P h).Nonempty) :
    ∃ key, Latest g P h key ∧
    let w := cash g P F T key (extras g P F h T s)
    (∀ i, 0 ≤ w i ∧ w i ≤ refundCap*g.publicTime P h i) ∧ Pricing.removal g P F w := by
  obtain ⟨key,hk⟩ := latest hc hh
  exact ⟨key,hk,(booked hc hh hf hs).all hc hh hk hp hf hs⟩

end
end R67.Era
