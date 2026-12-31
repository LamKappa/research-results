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

open R67.Era.Season
variable [prec : Season.Precision] {a : Season.Scene g P F h Y T}
    {i j : Mask D} {o : Occ V E}

variable {p : Finset V → D} {adj : Finset V → ℚ} {n f : Occ V E → ℚ}
   {A B : Finset (Finset V)} 


variable (c : Public.Scene g P F h S m ρ Y T Z)
  (u : Public.Allocation g P F S m ρ T b)
  (hs : Seats a p adj n) (hr : r ∈ T)

theorem tax_nn (a : Season.Scene g P F h Y T) (p : Finset V → D)
    (o : Occ V E) (J : Finset V) : 0 ≤ tax a p o J := by
  unfold tax
  split_ifs <;> decide +kernel

include hr hs
theorem term_income (hj : J ∈ presentOwners g P F r C)
    (hk : ¬Rebate.Hold g P F h T J) (hc : Era.count g P F r J ≤ a.cap J) :
    2*Cfg.due ≤ ∑ U ∈ traffic g P F r J,tax a p ⟨r,U⟩ J := by
  have hu := (present_at.mp hj).1
  have he := Rails.here a.clock hs.follow hr hu
  have ht : positions g r (p J) ⊆ traffic g P F r J := by
    have hy := positions_of_demand (P:=P) (F:=F) he
    rwa [(last_iff.mp (hs.follow J ⟨_,hr,hu⟩)).1] at hy
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun U _ _ => tax_nn a p ⟨r,U⟩ J))
  have hw (U) (hi : U ∈ positions g r (p J)) : tax a p ⟨r,U⟩ J=Cfg.due := by
    rw [tax,ite_eq_right hk,ite_eq_left ⟨hc,(at_site he hi).2⟩]
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,two_positions he,Nat.cast_ofNat]

omit hs in
include c in
theorem owned_tax (hj : J ∈ presentOwners g P F r C)
    (hk : Rebate.Hold g P F h T J) (hc : Era.count g P F r J=2)
    (a : Season.Scene g P F h Y T) (p : Finset V → D) :
    (heldAt r J:ℚ)*Cfg.doc ≤ ∑ U ∈ traffic g P F r J,tax a p ⟨r,U⟩ J := by
  let V₀ := (localRows g r C).filter fun U => direct g P F r U = J
  have ht : V₀ ⊆ traffic g P F r J := by
    intro U hu
    obtain ⟨hu',he⟩ := mem_filter.mp hu
    exact occupies (mem_filter.mp hu').1 (he ▸ speaker c hr (mem_filter.mp hu').1)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun U _ _ => tax_nn a p ⟨r,U⟩ J))
  have hw (U) (hi : U ∈ V₀) : tax a p ⟨r,U⟩ J=Cfg.doc := by
    rw [tax,ite_eq_left hk,ite_eq_left ⟨hc,(mem_filter.mp hi).2⟩]
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,show V₀.card=heldAt r J from exact_places c hr hj]

include c u in
theorem irreg_fee (hj : J ∈ presentOwners g P F r C) :
    bonus g P F T ρ b J r ≤ (∑ U ∈ traffic g P F r J,tax a p ⟨r,U⟩ J)+oversized a r J := by
  have hv := big_nn a r J
  have ht := sum_nonneg (s:=traffic g P F r J) (fun U _ => tax_nn a p ⟨r,U⟩ J)
  have hl := (charge_bound g P F T ρ b J r).2.1
  by_cases hk : Rebate.Hold g P F h T J
  · by_cases he : Leads g P F ρ J r
    · rw [no_first c u hr (present_part hj) he]
      exact add_nonneg ht hv
    exact (held_rate c u hr (present_part hj) hk).trans (le_add_of_le_of_nonneg
      (owned_tax c hr hj hk (held_two c hr hk he (present_at.mp hj).1) a p) hv)
  by_cases hc : Era.count g P F r J ≤ a.cap J
  · exact hl.trans (le_add_of_le_of_nonneg (term_income hs hr hj hk hc) hv)
  rw [oversized,ite_eq_left (lt_of_not_ge hc)]
  exact hl.trans (le_add_of_nonneg_of_le ht ((by decide +kernel : 2*Cfg.due ≤ 1).trans
    (Nat.one_le_cast.mpr (Season.base_pos.trans_le (a.low J)))))

theorem major_max (C : Finset V) :
    2*Cfg.a + (∑ J ∈ major g P F h T r C,2*adj J) ≤ 3 := by
  have hx := sum_le_sum (s:=major g P F h T r C) fun J _ =>
    mul_le_mul_of_nonneg_left (hs.ceil J) (by norm_num : (0:ℚ)≤2)
  rw [sum_const,nsmul_eq_mul] at hx
  have hb : ((major g P F h T r C).card:ℚ) ≤ 1 := by exact_mod_cast senior_unique a.clock hr
  linarith only [hx,mul_le_of_le_one_left (by decide +kernel : 0 ≤ 2*Cfg.K) hb,
    show 2*Cfg.a+2*Cfg.K ≤ 3 by decide +kernel]

include c u in
theorem irregular (hn : ¬a.usualGroup r C) :
    owed a ρ b adj r C ≤ (∑ U ∈ localRows g r C,n ⟨r,U⟩) + errorDue a r C := by
  have he := sum_le_sum (s:=localRows g r C) fun U hU =>
    hs.erratic r hr U (mem_filter.mp hU).1 (by
      unfold Season.Scene.normal
      rw [(mem_filter.mp hU).2]
      exact hn)
  rw [sum_rows a.clock hr C (fun J U => tax a p ⟨r,U⟩ J)] at he
  have hw := sum_le_sum fun J hj => irreg_fee c u hs hr (C:=C) (J:=J) hj
  rw [sum_add_distrib] at hw
  have hb := sum_nonneg (s:=presentOwners g P F r C) fun J _ =>
    stub_nn (g:=g) (P:=P) (F:=F) (h:=h) (T:=T) r J
  unfold Season.Scene.usualGroup at hn
  rw [owed,errorDue,Season.gap,ite_eq_right hn,sum_add_distrib]
  linarith only [major_max hs hr C,he,hw,hb]

end
end R65.Ledger
