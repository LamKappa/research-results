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

omit prec in
theorem marked_places (c : Public.Scene g P F h S m ρ Y T Z) (hr : r ∈ T)
    (hj : J ∈ presentOwners g P F r C) (k : ℚ) :
    (∑ U ∈ localRows g r C,if direct g P F r U=J then 0 else k) =
    (((localRows g r C).card:ℚ)-heldAt r J)*k := by
  have he := exact_places c hr hj
  have hK (U : Finset V) : (if direct g P F r U=J then 0 else k) =
      k-(if direct g P F r U=J then k else 0) := by split <;> simp
  simp_rw [hK]
  rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,he,sub_mul]

omit prec in
theorem little_room (c : Public.Scene g P F h S m ρ Y T Z)
    (hr : r ∈ T) (hj : J ∈ presentOwners g P F r C) (h₂ : live J 2 r)
    (hw : (localRows g r C).card ≤ 3) (hk : K ∈ presentOwners g P F r C) (hne : K≠J) :
    heldAt r K ≤ 1 := by
  have hs := people_exact c hr C
  have hl := single_le_sum (f:=heldAt r) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne,hk⟩ : K ∈ (presentOwners g P F r C).erase J)
  rw [←add_sum_erase _ (heldAt r) hj] at hs
  unfold live at h₂
  omega

include c u hr
omit prec in
theorem bonus_sum (hj : J ∈ presentOwners g P F r C) (hl : Leads g P F ρ J r) :
    (∑ K ∈ presentOwners g P F r C,bonus g P F T ρ b K r) ≤
      (∑ U ∈ localRows g r C,if direct g P F r U=J then 0 else Cfg.rate) := by
  rw [voice_sum c hr _ (fun K => if K=J then 0 else Cfg.rate)]
  apply sum_le_sum
  intro K _
  split
  next h => rw [h,no_first c u hr (present_part hj) hl,mul_zero]
  exact (charge_bound ..).2.2.1

omit prec in
theorem few_sum (hj : J ∈ presentOwners g P F r C) (hl : Leads g P F ρ J r)
    (hw : (localRows g r C).card ≤ 3) :
    (∑ K ∈ presentOwners g P F r C,bonus g P F T ρ b K r) ≤
      (((localRows g r C).card:ℚ)-2)*Cfg.doc := by
  have h₂ := (c.leading hr hl (u.valid _ (present_part hj))).1
  have hn : (2:ℚ) ≤ heldAt r J := by exact_mod_cast (show 2 ≤ heldAt r J from h₂)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_sub_left hn _)
    (show 0 ≤ Cfg.doc by decide +kernel))
  rw [←marked_places c hr hj,voice_sum c hr _ (fun K => if K=J then 0 else Cfg.doc)]
  apply sum_le_sum
  intro K hk
  split
  next h => rw [h,no_first c u hr (present_part hj) hl,mul_zero]
  next h =>
    have he := little_room c hr hj h₂ hw hk h
    rcases Nat.eq_zero_or_pos (heldAt r K) with hm|hm
    · rw [no_bonus hm,hm,Nat.cast_zero,zero_mul]
    rw [show heldAt r K=1 by omega,Nat.cast_one,one_mul]
    exact (charge_bound ..).2.2.2 he

omit prec in
theorem many_sum (hj : J ∈ presentOwners g P F r C) (hl : Leads g P F ρ J r) :
    (∑ K ∈ presentOwners g P F r C,bonus g P F T ρ b K r) ≤
      (((localRows g r C).card:ℚ)-2)*Cfg.rate := by
  have h₂ := (c.leading hr hl (u.valid _ (present_part hj))).1
  have hn : (2:ℚ) ≤ heldAt r J := by exact_mod_cast (show 2 ≤ heldAt r J from h₂)
  have ht := bonus_sum c u hr hj hl
  rw [marked_places c hr hj] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hn _)
    (show 0 ≤ Cfg.rate by decide +kernel))

end
end R65.Ledger
