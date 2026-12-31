import RP.SF167.UpgradedPayment
/-! Split the positions of an owner still alone into two nonempty
families summing to its terminal row. Repeated rows disjoint from
the terminal can first be removed in equal pairs. -/
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}


def avoids (i j : Mask D) := ∀ d, i d ≠ 0 → j d = 0
def cheap (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (r : Era V E)
    (J : Finset V) (i : Mask D) :=
  TwiceAt g r i ∧ avoids i (finalMask g P F T J)
def goodSites (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (r : Era V E)
    (J : Finset V) :=
  (traffic g P F r J).filter fun U => ¬cheap g P F T r J (word g U)

variable (hc : ActualClock g P F h Y T)
theorem good_pair (hd : word g U d ≠ 0) (hu : U ∈ goodSites g P F T r J)
    (hJ : g.target P F d=J) : positions g r d ⊆ goodSites g P F T r J := by
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  obtain ⟨hw,hU⟩ := (on_row (mem_filter.mp hu).1).mp hd
  intro W hW
  have hv := at_site hw hW
  refine mem_filter.mpr ⟨owner_row.mpr ⟨d,hJ,hw,hW⟩,?_⟩
  intro h
  have ht := (mem_filter.mp ((both h.1 hv.2).2.symm ▸ hU : U ∈ showing g r (word g W))).2
  exact he (ht.symm ▸ h)

theorem missed_ends (hu : U ∈ traffic g P F r J \ goodSites g P F T r J)
    (he : finalMask g P F T J d ≠ 0) : word g U d = 0 := by
  obtain ⟨hv,hh⟩ := mem_sdiff.mp hu
  have hc : cheap g P F T r J (word g U) := by
    by_contra hn
    exact hh (mem_filter.mpr ⟨hv,hn⟩)
  by_contra hd
  exact he (hc.2 d hd)

theorem two_cheap (hp : owners g P F (word g U)={J})
    (hu : U ∈ traffic g P F r J \ goodSites g P F T r J) :
    2 ≤ (traffic g P F r J \ goodSites g P F T r J).card := by
  obtain ⟨hv,hh⟩ := mem_sdiff.mp hu
  have hc : cheap g P F T r J (word g U) := by
    by_contra hn
    exact hh (mem_filter.mpr ⟨hv,hn⟩)
  have hs : showing g r (word g U) ⊆ traffic g P F r J \ goodSites g P F T r J := by
    intro W hw
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h₁,by rw [h₂,hp];simp⟩,
      fun hb => (mem_filter.mp hb).2 (h₂.symm ▸ hc)⟩
  exact hc.1.symm.trans_le (card_le_card hs)

def siteBit (g : Net V E D) (r : Era V E) (A : Finset (Finset V)) (v : V) : Bit :=
  if g.block r.old v ∈ A then 1 else 0

omit [Fintype D] in
theorem name_sum (A : Finset (Finset V)) (ha : A ⊆ g.active r.old) (d : D) :
    (∑ U ∈ A,word g U) d = g.sig (siteBit g r A) d := by
  have he (v : V) : ∑ U ∈ A, Net.tag U v = siteBit g r A v := by
    have h₁ (U) (hu : U ∈ A) :
        Net.tag U v = if g.block r.old v = U then 1 else 0 := by
      unfold Net.tag
      simp only [g.eq_of_in_part (parent_part (ha hu)),eq_comm (a:=U)]
    rw [sum_congr rfl h₁,sum_ite_eq]
    rfl
  rw [Finset.sum_apply,Net.sig,←he,←he,←sum_sub_distrib]
  rfl

omit [Fintype D] in
theorem name_meets (hq : W ∈ g.parts q.old) (hl : r.old ⊆ q.old)
    (v : V) : g.block r.old v ⊆ W ↔ v ∈ W :=
  ⟨fun h => h (g.block_self ..),inside_block hl (g.mem_parts ..) hq (g.block_self ..)⟩

end
end R67.Era
