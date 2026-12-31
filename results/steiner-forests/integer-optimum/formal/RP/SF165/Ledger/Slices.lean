import RP.SF165.Ledger.Apportion

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

variable {A : Finset (Finset V)}

def privateRows (g : Net V E D) (P F : Finset E) (J : Finset V) (A : Finset (Finset V)) :=
  A.filter fun U => owners g P F (word g U) = {J}
def crossed (g : Net V E D) (P F : Finset E) (J : Finset V) (A : Finset (Finset V)) :=
  A.filter fun U => J ∈ owners g P F (word g U) ∧ owners g P F (word g U) ≠ {J}
def neighbours (g : Net V E D) (P F : Finset E) (J : Finset V) (A : Finset (Finset V)) :=
  A.filter fun U => J ∉ owners g P F (word g U)

theorem by_status (A : Finset (Finset V)) (f : Finset V → ℚ) :
    (∑ U ∈ A,f U) = (∑ U ∈ privateRows g P F J A,f U) +
      (∑ U ∈ crossed g P F J A,f U)+(∑ U ∈ neighbours g P F J A,f U) := by
  simp only [privateRows,crossed,neighbours,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases he : owners g P F (word g U)={J}
  · simp [he]
  by_cases hj : J ∈ owners g P F (word g U) <;> simp [he,hj]

theorem no_cross (hx : (∑ U ∈ A,word g U) = finalMask g P F T J)
    (hn : (crossed g P F J A).card=0) :
    (∑ U ∈ privateRows g P F J A,word g U) = finalMask g P F T J := by
  funext d
  by_cases hd : g.target P F d=J
  · rw [←hx,sum_apply,sum_apply]
    apply sum_subset (filter_subset ..)
    intro U hu hU
    by_contra he
    have hj : J ∈ owners g P F (word g U) := owner_iff.mpr ⟨d,he,hd⟩
    have hm : U ∈ crossed g P F J A :=
      mem_filter.mpr ⟨hu,hj,fun h => hU (mem_filter.mpr ⟨hu,h⟩)⟩
    exact (card_pos.mpr ⟨_,hm⟩).ne' hn
  have ht : finalMask g P F T J d=0 := not_ne_iff.mp fun h => hd (last_iff.mp h).1
  rw [ht,sum_apply]
  exact sum_eq_zero fun U hu => not_ne_iff.mp fun he => hd (private_name (mem_filter.mp hu).2 he)

theorem side_name (hx : (∑ U ∈ A,word g U)=finalMask g P F T J)
    (hd : finalMask g P F T J d ≠ 0) :
    ∃ U ∈ A,word g U d ≠ 0 := by
  by_contra! he
  exact hd (by rw [←hx,sum_apply,sum_eq_zero he])

theorem one_cross (hx : (∑ U ∈ A,word g U)=finalMask g P F T J)
    (hn : (crossed g P F J A).card=1) : 1 ≤ (neighbours g P F J A).card := by
  obtain ⟨U,hu⟩ := card_eq_one.mp hn
  have hm : U ∈ crossed g P F J A := hu.symm ▸ mem_singleton_self _
  obtain ⟨hU,hj,hv⟩ := mem_filter.mp hm
  have hh : ∃ K ∈ owners g P F (word g U),K≠J := by
    by_contra! ht
    exact hv (eq_singleton_iff_unique_mem.mpr ⟨hj,ht⟩)
  obtain ⟨K,hk,hne⟩ := hh
  obtain ⟨d,hd,hk'⟩ := owner_iff.mp hk
  have hd' : g.target P F d ≠ J := fun h => hne (hk'.symm.trans h)
  have him : finalMask g P F T J d = 0 := not_ne_iff.mp fun h => hd' (last_iff.mp h).1
  by_contra! hv'
  have ha : (neighbours g P F J A).card=0 := by omega
  apply hd
  rw [←hx,sum_apply,sum_eq_single_of_mem U hU] at him
  · exact him
  intro W hw he
  have hh : J ∈ owners g P F (word g W) := by
    by_contra he'
    exact (card_pos.mpr (show (neighbours g P F J A).Nonempty from
      ⟨W,mem_filter.mpr ⟨hw,he'⟩⟩)).ne' ha
  have he' : owners g P F (word g W) = {J} := by
    by_contra he'
    have hs : W ∈ crossed g P F J A := mem_filter.mpr ⟨hw,hh,he'⟩
    exact he (mem_singleton.mp (hu ▸ hs))
  exact not_ne_iff.mp fun h => hd' (private_name he' h)

end
end R65.Ledger
