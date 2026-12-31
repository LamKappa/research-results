import RP.SF165.Ledger.Reach
import RP.SF165.Ledger.Apportion

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

open R67.Era.Season
variable [prec : Season.Precision] {a : Season.Scene g P F h Y T}
    {i j : Mask D} {o : Occ V E}

variable {A B : Finset (Finset V)}

open Season.Scene.Brief (normalWeight)

omit prec [Fintype D] [Fintype V] [DecidableEq E] in
theorem short_inj (hh : Rebate.Short g A i) :
    Set.InjOn (word g) A := by
  intro U hu W hw he
  by_contra hd
  let B := (A.erase U).erase W
  have hx : W ∈ A.erase U := mem_erase.mpr ⟨Ne.symm hd,hw⟩
  have ho : B ⊆ A := (erase_subset ..).trans (erase_subset ..)
  have hs := hh.1
  rw [←add_sum_erase _ _ hu,←add_sum_erase _ (word g) hx,←add_assoc,he,
    Binary.twice,zero_add] at hs
  exact notMem_erase U A (erase_subset W (A.erase U) (hh.2 B ho hs hu))

omit prec in
theorem priceable (ha : A ⊆ g.active r.old) (hh : Rebate.Short g A (finalMask g P F T J))
    (hu : U ∈ A) : ¬cheap g P F T r J (word g U) := by
  rintro ⟨hc,hx⟩
  obtain ⟨d,hd⟩ := user (ha hu)
  have he := congrFun hh.1 d
  rw [sum_apply,hx d hd,sum_eq_single_of_mem U hu] at he
  · exact hd he
  intro W hw hn
  by_contra hy
  apply hn
  exact short_inj hh hw hu (mem_filter.mp
    (show W ∈ showing g r (word g U) from (both hc hd).2.symm ▸ ((on_row (ha hw)).mp hy).2)).2

omit prec [Fintype D] [Fintype V] [DecidableEq E] in
theorem has_family (hx : Rebate.Short g A i) (hne : i ≠ 0) : A.Nonempty := by
  by_contra hn
  exact hne (hx.1.symm.trans (by rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]))

omit prec [Fintype D] [Fintype V] [DecidableEq E] in
theorem short_root (hh : Rebate.Short g A i)
    (hu : U ∈ A) (he : word g U=i) : A={U} := by
  have hs := singleton_subset_iff.mpr hu
  exact (hh.2 _ hs (by rw [sum_singleton,he])).antisymm hs

omit prec [Fintype D] [Fintype V] [DecidableEq E] in
theorem no_roots (hh : Rebate.Short g A i) (hn : 1 < A.card) (hu : U ∈ A) :
    word g U ≠ i := by
  intro he
  rw [short_root hh hu he,card_singleton] at hn
  exact (lt_irrefl _ hn)

omit prec in
theorem marked_weight (hr : finalMask g P F T J d≠0) (hu : word g U d≠0) :
    normalWeight g P F T J ⟨r,U⟩=1 := ite_eq_right fun h => hr (h.2 _ hu)

omit prec in
theorem short_weight (ha : A ⊆ g.active r.old)
    (hh : Rebate.Short g A (finalMask g P F T J)) (hu : U ∈ A) :
    normalWeight g P F T J ⟨r,U⟩=1 :=
  ite_eq_right (priceable ha hh hu)

omit prec in
theorem pure_avoids (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hj : Rebate.Hold g P F h T J) (hp : Rebate.Fav g P F h T J)
    (hi : i ∈ g.labels P h) (hd : i≠finalMask g P F T J) (he : Pricing.priority g P h i=true) :
    avoids i (finalMask g P F T J) := by
  have ht := last_posted hc (Rebate.last hc hj)
  intro d hx
  by_contra hy
  exact hd (Net.exclusive hh hi ht ((Pricing.preferred hh hi).mp he)
    ((Pricing.preferred hh ht).mp hp) hx hy)

end
end R65.Ledger
