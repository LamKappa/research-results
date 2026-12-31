import RP.SF165.Ledger.Path

namespace R65.Rebate
open R67 R67.Era Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D} {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)


/-- A side of pure positions sufficient for the last label, reduced only
by deletion. No connectivity outside the ordinary history is assumed. -/
def Short (g : Net V E D) (H : Finset (Finset V)) (i : Mask D) :=
  (∑ W ∈ H,word g W) = i ∧
    ∀ Z ⊆ H,(∑ W ∈ Z,word g W) = i → H ⊆ Z

omit [Fintype V] [DecidableEq E] [Fintype D] in
theorem trim {H : Finset (Finset V)} (hh : (∑ W ∈ H,word g W) = i) :
    ∃ Z ⊆ H,Short g Z i := by
  let R := H.powerset.filter fun Z => (∑ W ∈ Z,word g W) = i
  have ht : H ∈ R := mem_filter.mpr ⟨mem_powerset_self _,hh⟩
  obtain ⟨Z,hz,hm⟩ := exists_min_image R Finset.card ⟨_,ht⟩
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hz
  refine ⟨Z,mem_powerset.mp h₀,h₁,?_⟩
  intro Y hy he
  have hk := hm Y (mem_filter.mpr ⟨mem_powerset.mpr (hy.trans (mem_powerset.mp h₀)),he⟩)
  exact (eq_of_subset_of_card_le hy hk).symm.subset

omit [Fintype D] in
theorem name_value {f : V → Prop} (hs : ∀ u v,g.walk r.old u v → f u → f v)
    (ha : ∀ d,f (g.ask d).1 ↔ f (g.ask d).2)
    (hu : U ∈ g.active r.old) (d : D) :
    (if (∀ x ∈ U,f x) then 0 else word g U d) =
      if f (g.ask d).1 then 0 else word g U d := by
  by_cases hd : word g U d = 0
  · rw [hd]
    simp
  have he (x) (hx : x ∈ U) : (∀ y ∈ U,f y) ↔ f x :=
    ⟨fun h => h x hx,fun h y hy => hs _ _ (g.same_part (parent_part hu) hx hy) h⟩
  obtain ⟨_,hU⟩ := (on_row hu).mp hd
  have hit : (∀ y ∈ U,f y) ↔ f (g.ask d).1 := by
    rcases mem_insert.mp hU with h|h
    · exact he _ ((g.eq_of_in_part (parent_part hu) _).mpr h)
    exact (he _ ((g.eq_of_in_part (parent_part hu) _).mpr (mem_singleton.mp h))).trans (ha d).symm
  by_cases hy : ∀ y ∈ U,f y
  · rw [ite_eq_left hy, ite_eq_left (hit.mp hy)]
  rw [ite_eq_right hy,ite_eq_right (mt hit.mpr hy)]

theorem reaches {H : Finset (Finset V)} (hH : H ⊆ g.active r.old)
    (hm : Short g H (finalMask g P F T J)) (hu : U ∈ H) : Touch g P F T J r U := by
  intro f hs ha hv
  by_contra! hn
  let keep (W : Finset V) := ¬∀ x ∈ W, f x
  have he : (∑ W ∈ H.filter keep,word g W) = finalMask g P F T J := by
    funext d
    have hv (W) (hw : W ∈ H) :
        (if keep W then word g W d else 0) =
          if f (g.ask d).1 then 0 else word g W d := by
      rw [← name_value hs ha (hH hw) d]
      simp only [keep,ite_not]
    simp only [Finset.sum_apply,sum_filter]
    rw [sum_congr rfl hv]
    by_cases hd : f (g.ask d).1
    · have he : finalMask g P F T J d = 0 := Classical.byContradiction fun ht => hn d ht hd
      simp [he,hd]
    · simpa [hd,Finset.sum_apply] using congrFun hm.1 d
  exact (mem_filter.mp (hm.2 _ (filter_subset ..) he hu)).2 hv

end
end R65.Rebate
