import RP.SF165.Ledger.Slices
import RP.SF165.Ledger.SmallIncome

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

def netRoom (g : Net V E D) (P F : Finset E) (J : Finset V) (n : Occ V E → ℚ)
    (r : Era V E) (U : Finset V) := n ⟨r,U⟩ - if direct g P F r U=J then 0 else Cfg.rate

include hr hj hm in
theorem neighbours_off (a : Season.Scene g P F h Y T)
    (hu : U ∈ localRows g r C) (he : J ∉ owners g P F (word g U)) :
    ∀ K ∈ owners g P F (word g U),¬senior g P F h T r K := by
  intro K hk hK
  have h' := local_person a.clock hr hu hk
  have hv := isolated_later a.clock hr (senior_wait hm) (senior_wait hK)
    ((present_at.mp hj).2.trans (present_at.mp h').2.symm)
  exact he (hv.symm ▸ hk)

include hr hs hc hA hm
include hj in
theorem others_floor :
    ((neighbours g P F J A).card:ℚ)*(Rate.pureBase-Cfg.rate) ≤
      ∑ U ∈ neighbours g P F J A,netRoom g P F J n r U := by
  apply sum_floor
  intro U hu
  obtain ⟨hw,h₀⟩ := mem_filter.mp hu
  have hv := hA hw
  have he := (hs.ordinary r hr U (mem_filter.mp hv).1
    (room_normal hc hv) (neighbours_off hr hj hm a hv h₀)).1
  have hl : Rate.pureBase ≤ n ⟨r,U⟩ := by
    simpa only [Rate.pureBase,mul_comm Cfg.a] using he
  apply sub_le_sub hl
  split
  · exact (by decide +kernel : 0 ≤ Cfg.rate)
  exact le_rfl

theorem through_floor (hu : U ∈ crossed g P F J A) :
    Rate.spend (adj J) ≤ n ⟨r,U⟩ := by
  obtain ⟨hw,h₀,h₁⟩ := mem_filter.mp hu
  have hv := hA hw
  simpa only [ite_eq_right h₁] using
    hs.joined r hr U (mem_filter.mp hv).1 (room_normal hc hv) J h₀ hm

theorem through_net (hu : U ∈ crossed g P F J A) :
    Rate.spend (adj J)-Cfg.rate ≤ netRoom g P F J n r U := by
  apply sub_le_sub (through_floor hs hr hc hm hA hu)
  split
  · exact (by decide +kernel : 0 ≤ Cfg.rate)
  exact le_rfl

include c ha
theorem private_net (hu : U ∈ privateRows g P F J A) :
    netRoom g P F J n r U = n ⟨r,U⟩ ∧ 0 ≤ n ⟨r,U⟩ ∧
    ((∃ d,finalMask g P F T J d≠0 ∧ word g U d≠0) → (Cfg.a+adj J)/4 ≤ n ⟨r,U⟩) := by
  obtain ⟨hw,he⟩ := mem_filter.mp hu
  have hv := hA hw
  have hj : J ∈ owners g P F (word g U) := by rw [he];exact mem_singleton_self _
  have hl := hs.joined r hr U (mem_filter.mp hv).1 (room_normal hc hv) J hj hm
  rw [ite_eq_left he] at hl
  have hd := speaker c hr (mem_filter.mp hv).1
  rw [he,mem_singleton] at hd
  refine ⟨by rw [netRoom,ite_eq_left hd,sub_zero],?_,?_⟩
  · refine le_trans ?_ hl
    split
    · exact div_nonneg ha (by norm_num)
    exact le_rfl
  intro h
  rwa [ite_eq_left h] at hl

include hx in
theorem all_private (h₀ : (crossed g P F J A).card=0) :
    Cfg.a+adj J ≤ ∑ U ∈ privateRows g P F J A,netRoom g P F J n r U := by
  let I := privateRows g P F J A
  obtain ⟨X,hX,hb⟩ := Rebate.trim (no_cross hx h₀)
  have hl (U) (hu : U ∈ I) := private_net c hs hr hc hm ha hA hu
  have h' := hs.parcel r hr J hm X ((hX.trans (filter_subset ..)).trans
      (hA.trans (filter_subset ..)))
    (fun _ hu => ⟨room_normal hc (hA (mem_filter.mp (hX hu)).1),(mem_filter.mp (hX hu)).2⟩) hb
  rw [sum_congr rfl (fun U hu => (hl U hu).1)]
  exact h'.trans (sum_le_sum_of_subset_of_nonneg hX (fun U hu _ => (hl U hu).2.1))

end
end R65.Ledger
