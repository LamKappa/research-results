import RP.SF165.Ledger.NetShore
import RP.SF165.Ledger.RegularFlow
import RP.SF165.Ledger.Irregular

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

open R67.Era.Season
variable [prec : Season.Precision] {a : Season.Scene g P F h Y T}
    {i j : Mask D} {o : Occ V E}

variable {p : Finset V → D} {adj : Finset V → ℚ} {n f : Occ V E → ℚ}
   {A B : Finset (Finset V)} 


variable (c : Public.Scene g P F h S m ρ Y T Z)
  (u : Public.Allocation g P F S m ρ T b)
  (hs : Seats a p adj n) (hr : r ∈ T)

variable (hc : a.usualGroup r C) (hj : J ∈ presentOwners g P F r C)
    (hm : senior g P F h T r J) (ha : 0 ≤ Cfg.a+adj J)
    (hA : A ⊆ localRows g r C) (hx : (∑ U ∈ A,word g U)=finalMask g P F T J)
include c hs hr hc hj hm ha hx hA in
theorem one_shore (ht : Top g ρ r d) (hd : finalMask g P F T J d≠0) :
    Cfg.a+adj J ≤ ∑ U ∈ A,netRoom g P F J n r U := by
  let I := privateRows g P F J A
  let M := crossed g P F J A
  let O := neighbours g P F J A
  have h₀ := others_floor hs hr hc hj hm hA
  let f := netRoom g P F J n r
  have hm' (W) (hw : W ∈ M) := through_net hs hr hc hm hA hw
  have hi (W) (hw : W ∈ I) := private_net c hs hr hc hm ha hA hw
  have hk (W) (hw : W ∈ I) : 0 ≤ f W := (hi W hw).2.1.trans_eq (hi W hw).1.symm
  have ht₁ := sum_floor f (Rate.spend (adj J)-Cfg.rate) hm'
  rw [by_status (g:=g) (P:=P) (F:=F) (J:=J)]
  change Cfg.a + adj J ≤ (∑ U ∈ I,f U)+(∑ U ∈ M,f U)+(∑ U ∈ O,f U)
  change (O.card:ℚ)*(Rate.pureBase-Cfg.rate) ≤ ∑ U ∈ O,f U at h₀
  by_cases hz : M.card=0
  · have hh : Cfg.a+adj J ≤ ∑ U ∈ I,f U := all_private c hs hr hc hm ha hA hx hz
    rw [hz,Nat.cast_zero,zero_mul] at ht₁
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hh ht₁)
      ((mul_nonneg (Nat.cast_nonneg _) (by decide +kernel : 0 ≤ Rate.pureBase-Cfg.rate)).trans h₀)
  have hl : M.card=1 ∧ 1 ≤ O.card ∨ 2 ≤ M.card := by
    by_cases h₁ : M.card=1
    · exact .inl ⟨h₁,one_cross hx h₁⟩
    exact .inr (by omega)
  obtain ⟨U,hu,he⟩ := side_name hx hd
  have hU := (mem_filter.mp (hA hu)).1
  have ho : J ∈ owners g P F (word g U) := owner_iff.mpr ⟨_,he,(last_iff.mp hd).1⟩
  by_cases ho' : owners g P F (word g U)={J}
  · have hpos : U ∈ I := mem_filter.mpr ⟨hu,ho'⟩
    have hp : (Cfg.a+adj J)/4 ≤ f U := ((hi U hpos).2.2 ⟨_,hd,he⟩).trans_eq (hi U hpos).1.symm
    have hi' := hp.trans (single_le_sum hk hpos)
    have hc' := Rate.net_shore (adj J) M.card O.card true hl
    rw [Rate.bit,ite_eq_left rfl] at hc'
    linarith only [h₀,ht₁,hi',hc']
  have hp : U ∈ M := mem_filter.mpr ⟨hu,ho,ho'⟩
  have hv : Rate.spend (adj J) ≤ f U := by
    unfold f
    rw [netRoom,
      top_place c hr hU ht he,(last_iff.mp hd).1,ite_eq_left rfl,sub_zero]
    exact through_floor hs hr hc hm hA hp
  have hh := extra_floor (A:=M) (B:={U}) f _ _ (singleton_subset_iff.mpr hp) hm'
    (fun W hW => (mem_singleton.mp hW).symm ▸ hv)
  rw [card_singleton,Nat.cast_one] at hh
  have hc' := Rate.net_shore (adj J) M.card O.card false hl
  simp only [Rate.bit,Bool.false_eq_true,ite_false] at hc'
  linarith only [hh,h₀,sum_nonneg hk,hc']

include c hs hr hc hj hm ha u in
theorem senior_room :
    owed a ρ b adj r C ≤ (∑ U ∈ localRows g r C,n ⟨r,U⟩)+errorDue a r C := by
  obtain ⟨d,he,ht,hd,A,B,h₁,h₂,hx,hy⟩ := from_earlier hr c hj hm.1 hm.2
  have hs₀ : A ⊆ localRows g r C := by rw [←h₂];exact subset_union_left
  have hs₁ : B ⊆ localRows g r C := by rw [←h₂];exact subset_union_right
  have hu := add_le_add (one_shore c hs hr hc hj hm ha hs₀ hx ht hd)
    (one_shore c hs hr hc hj hm ha hs₁ hy ht hd)
  rw [←sum_union h₁,h₂] at hu
  unfold netRoom at hu
  rw [sum_sub_distrib] at hu
  have hv : major g P F h T r C={J} := by
    have hJ : J ∈ major g P F h T r C := mem_filter.mpr ⟨hj,hm⟩
    exact eq_singleton_iff_unique_mem.mpr ⟨hJ,
      fun _ hk => card_le_one.mp (senior_unique a.clock hr) _ hk _ hJ⟩
  rw [owed,hv,sum_singleton]
  linarith only [hu,bonus_sum c u hr hj ⟨_,he,ht⟩,error_pos a r C]

include c u hs in
theorem chamber (hl : ∀ J,0 ≤ Cfg.a+adj J) (hr : r ∈ T) (hC : C ∈ clusters g r) :
    owed a ρ b adj r C ≤ (∑ U ∈ localRows g r C,n ⟨r,U⟩)+errorDue a r C := by
  by_cases hc : a.usualGroup r C
  · rcases (major g P F h T r C).eq_empty_or_nonempty with hn|hn
    · exact simple_room c u hs hr hc hn hC
    obtain ⟨J,hj⟩ := hn
    obtain ⟨hj,hm⟩ := mem_filter.mp hj
    exact senior_room c u hs hr hc hj hm (hl J)
  exact irregular c u hs hr hc

include c u in
theorem cell_pay (hx : Seats a p adj (netDue g P F adj f)) (hl : ∀ J,0 ≤ Cfg.a+adj J) :
    Across a ρ b adj f :=
  fun _ hr _ hC => taken hx hr (chamber c u hx hl hr hC)

end
end R65.Ledger
