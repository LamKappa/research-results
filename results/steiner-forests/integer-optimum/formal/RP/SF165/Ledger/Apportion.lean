import RP.SF165.Ledger.SeatMap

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

omit prec in
theorem sum_rows (hc : ActualClock g P F h Y T) (hr : r ∈ T) (C : Finset V)
    (v : Finset V → Finset V → ℚ) :
    ∑ U ∈ localRows g r C,∑ J ∈ owners g P F (word g U),v J U =
    ∑ J ∈ presentOwners g P F r C,∑ U ∈ traffic g P F r J,v J U := by
  have hv (U) (hu : U ∈ localRows g r C) :
      (owners g P F (word g U)) =
        (presentOwners g P F r C).filter fun J => U ∈ traffic g P F r J := by
    ext J
    simp only [mem_filter,traffic,(mem_filter.mp hu).1,true_and]
    exact ⟨fun h => ⟨local_person hc hr hu h,h⟩,And.right⟩
  rw [sum_congr rfl (g:=fun U => ∑ J ∈ presentOwners g P F r C with
    U ∈ traffic g P F r J,v J U) (fun U hu => by rw [←hv U hu])]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun J hj => ?_
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (rows_in hc hr hj)]

omit prec in
theorem close_total (hc : ActualClock g P F h Y T) (hr : r ∈ T) (C : Finset V)
    (adj : Finset V → ℚ) :
    (∑ U ∈ localRows g r C,nearDue g P F adj ⟨r,U⟩) =
    ∑ J ∈ presentOwners g P F r C,2*closePair g P F r adj J := by
  rw [show (∑ U ∈ localRows g r C,nearDue g P F adj ⟨r,U⟩) =
      ∑ J ∈ presentOwners g P F r C,∑ _U ∈ traffic g P F r J,closePair g P F r adj J from
      sum_rows hc hr C (fun J _ => closePair g P F r adj J)]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_const,nsmul_eq_mul,←show Era.count g P F r J = (traffic g P F r J).card from rfl]
  unfold closePair
  split
  next he => rw [he,Nat.cast_ofNat]
  simp only [mul_zero]

def major (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (r : Era V E) (C : Finset V) :=
  (presentOwners g P F r C).filter (senior g P F h T r)

omit prec in
theorem classical_hold (hj : Rebate.Hold g P F h T J) : chosenLast g P F h T J :=
  ⟨hj.1,(mul_le_mul_of_nonneg_right (by decide +kernel : R67.ε ≤ Cfg.δ) (age_nn ..)).trans hj.2⟩

omit prec in
theorem senior_wait (hj : senior g P F h T r J) : longWait g P F h T r J :=
  ⟨hj.1,classical_hold hj.2⟩

omit prec in
theorem senior_unique (hc : ActualClock g P F h Y T) (hr : r ∈ T) :
    (major g P F h T r C).card ≤ 1 := by
  apply card_le_one.mpr
  intro J hj K hk
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hk
  exact isolated_later hc hr (senior_wait h₂) (senior_wait h₄)
    ((present_at.mp h₁).2.trans (present_at.mp h₃).2.symm)

theorem remaining (hs : Seats a p adj n) (r : Era V E) (C : Finset V) :
    ∑ J ∈ presentOwners g P F r C,2*adj J =
    (∑ J ∈ presentOwners g P F r C,2*closePair g P F r adj J) +
    ∑ J ∈ major g P F h T r C,2*adj J := by
  rw [major,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro J hj
  unfold senior closePair
  rcases (present_two hj).eq_or_lt with h₂|h₂
  · simp [h₂.symm]
  by_cases hk : Rebate.Hold g P F h T J
  · simp [h₂,h₂.ne',hk]
  simp [hk,hs.off J hk]

def owed (_a : Season.Scene g P F h Y T) (ρ : D → ℕ) (b : Finset V → Stop.Crown V)
    (adj : Finset V → ℚ) (r : Era V E) (C : Finset V) :=
  2*Cfg.a + (∑ J ∈ presentOwners g P F r C,bonus g P F T ρ b J r) +
    ∑ J ∈ major g P F h T r C,2*adj J

theorem taken (hs : Seats a p adj (netDue g P F adj f)) (hr : r ∈ T)
    (h₁ : owed a ρ b adj r C ≤ (∑ U ∈ localRows g r C,netDue g P F adj f ⟨r,U⟩)+errorDue a r C) :
    targetDue g P F T ρ b adj r C ≤ (∑ U ∈ localRows g r C,f ⟨r,U⟩)+errorDue a r C := by
  unfold netDue owed at h₁
  rw [sum_sub_distrib,close_total a.clock hr] at h₁
  rw [targetDue,sum_add_distrib,remaining hs]
  linarith only [h₁]

end
end R65.Ledger
