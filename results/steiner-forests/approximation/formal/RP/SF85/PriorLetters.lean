import RP.SF85.LevelsCount
namespace R85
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

variable [tune : Precision]
namespace Scene
variable (a : Scene g P F h Y T)


include a
theorem direct_sub (hr : r ∈ T) (ho : r.old ⊆ q.old)
    (hw : B ∈ traffic g P F q J) (hs : soloNow g P F r J)
    (hx : preSeats g P F r J B={U}) :
    word g U=g.isolate P F J (word g B) := by
  have hf : U ∈ preSeats g P F r J B := by rw [hx];simp
  have hu := (mem_filter.mp hf).1
  funext d
  by_cases he : g.target P F d=J
  · rw [show g.isolate P F J (word g B) d=word g B d from ite_eq_left he]
    have hiff : word g U d ≠ 0 ↔ word g B d ≠ 0 := by
      rw [on_row (mem_filter.mp hw).1]
      refine ⟨fun h => no_close ho hw hx he h,?_⟩
      rintro ⟨hn,hpos⟩
      obtain ⟨W,hb,ht⟩ := has_prior ho hpos
      have h' : W ∈ preSeats g P F r J B :=
        mem_filter.mpr ⟨owner_row.mpr ⟨_,he,prior_wait ho hn,hb⟩,ht⟩
      rw [hx,mem_singleton] at h'
      exact h' ▸ (at_site (prior_wait ho hn) hb).2
    rcases bit_cases (word g U d) with h|h
    · exact h.trans (not_not.mp (mt hiff.mpr (not_not.mpr h))).symm
    exact h.trans ((bit_cases _).resolve_left (hiff.mp (ne_zero_of_eq_one h))).symm
  have hh : word g U d=0 := Classical.byContradiction fun h => he (a.solo_target hr hu hs h)
  rw [hh]
  exact (ite_eq_right he).symm

theorem direct_row (hr : r ∈ T) (ho : r.old ⊆ q.old)
    (hw : B ∈ traffic g P F q J) (hs : soloNow g P F r J)
    (hx : B ∉ ups g P F r q J) :
    ∃ U ∈ traffic g P F r J,word g U=g.isolate P F J (word g B) := by
  have hl : (preSeats g P F r J B).card ≤ 1 :=
    le_of_not_gt fun e => hx (mem_filter.mpr ⟨hw,e⟩)
  obtain ⟨U,hu⟩ := prior_seat ho hw
  exact ⟨U,(mem_filter.mp hu).1,
    a.direct_sub hr ho hw hs (eq_singleton_iff_unique_mem.mpr
      ⟨hu,fun _ h => card_le_one.mp hl _ h _ hu⟩)⟩

theorem from_triple (hr : r ∈ T) (hq : q ∈ T)
    (hw : B ∈ traffic g P F q J) (hs : soloNow g P F r J)
    (h₁ : count g P F r J=3) (h₂ : count g P F q J=3)
    (hm : ¬prior g P F T q J) :
    ∃ U ∈ traffic g P F r J,word g U=g.isolate P F J (word g B) := by
  have ht : r.finish ≤ q.finish :=
    le_of_not_gt fun e => hm ⟨r,hr,e.le,hs,.inr h₁⟩
  have ho := (a.clock.nested hr hq ht).1
  apply a.direct_row hr ho hw hs
  intro he
  have hv := ups_bound (g:=g) ho J P F
  have hz := card_pos.mpr (show (ups g P F r q J).Nonempty from ⟨_,he⟩)
  omega

theorem last_match (hr : r ∈ T) (hq : q ∈ T)
    (hs : soloNow g P F r J) (h₂ : count g P F q J=2)
    (hl : count g P F r J=2 ∨ count g P F r J=3) :
    ∃ U ∈ traffic g P F r J,word g U=finalMask g P F T J := by
  rcases hl with hm|hm
  · obtain ⟨U,hu⟩ := card_pos.mp (show 0<(traffic g P F r J).card from
      (show 0<2 by decide).trans_eq hm.symm)
    exact ⟨U,hu,a.pair_of_two hr hu hm (a.singleton_owner hr hu hs)⟩
  have ht : r.finish ≤ q.finish := by
    by_contra! hn
    have := count_mono (P:=P) (F:=F) (J:=J) (g:=g) (a.clock.nested hq hr hn.le).1
    omega
  have ho := (a.clock.nested hr hq ht).1
  have hv := ups_bound (g:=g) ho J P F
  obtain ⟨W,hw,hn⟩ := not_subset.mp (show ¬traffic g P F q J ⊆ ups g P F r q J by
    intro he
    have hc : count g P F q J ≤ (ups g P F r q J).card := card_le_card he
    omega)
  obtain ⟨U,hu,he⟩ := a.direct_row hr ho hw hs hn
  obtain ⟨hW,hJ⟩ := mem_filter.mp hw
  exact ⟨U,hu,he.trans (two_rows a.clock hq hW hJ h₂)⟩
end Scene

end Season
end Era
end
end R85
