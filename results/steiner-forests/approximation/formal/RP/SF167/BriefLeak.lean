import RP.SF167.RegularGroup
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)


omit [Fintype E] [DecidableEq D] in
theorem brief_leak (a : Scene g P F h Y T) (J) :
    (∑ t ∈ T,leakage a t J*t.len) ≤ 2*ε*age g P F T J := by
  have ha := mul_nonneg eps_pos.le (age_nn g P F T J)
  by_cases hs : lastAlone g P F T J ∧ ¬chosenLast g P F h T J
  · have hh : g.publicTime P h (finalMask g P F T J)<ε*age g P F T J :=
      lt_of_not_ge fun he => hs.2 ⟨hs.1,he⟩
    rw [use_time a.clock] at hh
    have he : Price.a≤1 := by norm_num [Price.a,activityRate]
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh.le (by norm_num : (0:ℚ)≤2))
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ t.pos.le
    unfold leakage
    split
    next h =>
      obtain ⟨U,hu⟩ := card_pos.mp (private_iff.mp h.1).1
      have hw : U ∈ showing g t (finalMask g P F T J) :=
        mem_filter.mpr ⟨(mem_filter.mp hu).1,terminal a.clock ht hu (oneAt a.clock ht h.1 hu) h.2.1⟩
      have hx : 1 ≤ events g t (finalMask g P F T J) := by
        unfold events
        exact_mod_cast (show 1 ≤ (showing g t (finalMask g P F T J)).card from
          card_pos.mpr ⟨U,hw⟩)
      linarith only [hx,he]
    unfold events
    positivity
  have he : (∑ t ∈ T,leakage a t J*t.len)=0 := by
    apply sum_eq_zero
    intro t ht
    rw [leakage,ite_eq_right,zero_mul]
    exact fun h => hs ⟨⟨t,ht,h.1,h.2.1⟩,h.2.2⟩
  linarith only [he,ha]

omit [Fintype E] [DecidableEq D] in
theorem leak_total (a : Scene g P F h Y T) :
    (∑ t ∈ T, (∑ J,leakage a t J)*t.len) ≤ ε*g.bill F := by
  simp only [sum_mul]
  rw [sum_comm]
  have he := sum_le_sum (s:=univ) fun J _ => brief_leak a J
  rw [←mul_sum] at he
  linarith only [he,mul_le_mul_of_nonneg_left (total_ages a.clock a.minimal a.history) eps_pos.le]

theorem owners_cost (b : Occ V E) :
    (∑ J ∈ owners g P F (letter g b),B.requestAt J b)=
      B.claim b+∑ J,B.pureSlot J b := by
  have h₀ (J) (hp : J ∉ owners g P F (letter g b)) : B.pureSlot J b=0 := by
    rw [pureSlot,ite_eq_right]
    exact fun h => hp ((mem_filter.mp h).2.2.symm ▸ mem_singleton_self _)
  by_cases hm : mixed g P F (letter g b)
  · have hn : (∑ J,B.pureSlot J b)=0 := by
      apply sum_eq_zero
      intro J _
      rw [pureSlot,ite_eq_right]
      exact fun h => no_mix (mem_filter.mp h).2.2 hm
    simp [requestAt,claim,hm,hn]
  simp only [requestAt,claim,ite_eq_right hm,zero_add]
  exact sum_subset (subset_univ _) fun J _ h => h₀ J h

theorem requests :
    (∑ t ∈ T,(∑ J,B.load J t)*t.len) = total (book g T) B.claim+B.pureTotal := by
  rw [pureTotal,←total.all,←total.add,total.over,sumOver]
  apply sum_congr rfl
  intro t _
  simp only [load,traffic,sum_filter]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro U _
  rw [← B.owners_cost (⟨t,U⟩:Occ V E)]
  congr 1
  rw [←sum_filter]
  simp

end Brief
end
end R67.Era.Season.Scene
