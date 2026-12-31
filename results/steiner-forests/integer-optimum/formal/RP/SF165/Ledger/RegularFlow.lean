import RP.SF165.Ledger.SmallIncome
import RP.SF165.Ledger.TotalVoice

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

variable (hc : a.usualGroup r C) (hn : major g P F h T r C = ∅)

theorem recover_error (hj : J ∈ presentOwners g P F r C) :
    stub g P F h T r J ≤ errorDue a r C := by
  have hv := single_le_sum (f:=fun K => stub g P F h T r K+oversized a r K)
    (fun _ _ => add_nonneg (stub_nn ..) (big_nn ..)) hj
  apply le_trans (le_add_of_nonneg_right (big_nn a r J))
  apply le_trans hv
  apply le_add_of_nonneg_left
  unfold Season.gap
  split <;> norm_num

include hs hr hc hn
theorem plain_min :
    ((localRows g r C).card:ℚ)*Rate.pureBase ≤ ∑ U ∈ localRows g r C,n ⟨r,U⟩ :=
  sum_floor _ _ fun _ hu => (group_minimum hs hr hc hn hu).1

theorem two_income (hj : J ∈ presentOwners g P F r C)
    (hw : (localRows g r C).card=2) :
    2*Cfg.a ≤ (∑ U ∈ localRows g r C,n ⟨r,U⟩)+errorDue a r C := by
  by_cases he : 1 < (presentOwners g P F r C).card
  · apply le_add_of_le_of_nonneg _ (error_pos ..)
    have hx := sum_floor (A:=localRows g r C) (fun U => n ⟨r,U⟩) Cfg.a
      fun _ hu => (group_minimum hs hr hc hn hu).2.2 (all_heavy a.clock hr hw he hu)
    simpa only [hw,Nat.cast_ofNat] using hx
  have heq : presentOwners g P F r C={J} :=
    eq_singleton_iff_unique_mem.mpr ⟨hj,fun _ hk => card_le_one.mp (le_of_not_gt he) _ hk _ hj⟩
  have h₀ : privateTime g P F r J := by rw [privateTime,(present_at.mp hj).2,heq]
  have h₂ : Era.count g P F r J=2 := by
    rw [Era.count,all_here a.clock hr hj (hw.le.trans (present_two hj)),hw]
  by_cases hk : Rebate.Hold g P F h T J
  · apply le_add_of_le_of_nonneg _ (error_pos ..)
    have hx := sum_floor (A:=localRows g r C) (fun U => n ⟨r,U⟩) Cfg.a fun _ hu =>
      hs.solitary r hr _ (mem_filter.mp hu).1 (room_normal hc hu) J
        (alone_row a.clock hr heq hu) h₂ hk
    simpa only [hw,Nat.cast_ofNat] using hx
  have hu := recover_error (a:=a) hj
  rw [stub,ite_eq_left ⟨⟨h₀,h₂⟩,hk⟩] at hu
  exact le_add_of_nonneg_of_le ((mul_nonneg (Nat.cast_nonneg _)
    (by decide +kernel : 0≤Rate.pureBase)).trans (plain_min hs hr hc hn)) hu

include c u in
theorem simple_room (hC : C ∈ clusters g r) :
    owed a ρ b adj r C ≤ (∑ U ∈ localRows g r C,n ⟨r,U⟩)+errorDue a r C := by
  obtain ⟨J,hj,hl⟩ := has_lead c hr hC
  unfold owed
  rw [hn,sum_empty,add_zero]
  have h₀ := at_least (a.clock.sound _ hr) hC
  by_cases hw : (localRows g r C).card = 2
  · have hl := few_sum c u hr hj hl (by omega)
    rw [hw,Nat.cast_ofNat,sub_self,zero_mul] at hl
    linarith only [hl,two_income hs hr hc hn hj hw]
  apply le_add_of_le_of_nonneg _ (error_pos ..)
  by_cases hw' : (localRows g r C).card = 3
  · by_cases hm : 1 < (presentOwners g P F r C).card
    · have hl := few_sum c u hr hj hl hw'.le
      rw [hw',Nat.cast_ofNat] at hl
      linarith only [hl,room_three hs hr hc hn hw' hm]
    have heq : presentOwners g P F r C={J} :=
      eq_singleton_iff_unique_mem.mpr ⟨hj,fun _ hk => card_le_one.mp (le_of_not_gt hm) _ hk _ hj⟩
    rw [heq,sum_singleton,no_first c u hr (present_part hj) hl,add_zero]
    have ht := plain_min hs hr hc hn
    rw [hw',Nat.cast_ofNat] at ht
    exact (by decide +kernel : 2*Cfg.a ≤ 3*Rate.pureBase).trans ht
  exact le_trans (add_le_add le_rfl (many_sum c u hr hj hl))
    ((Rate.regular_group _ (by omega)).trans (plain_min hs hr hc hn))

end
end R65.Ledger
