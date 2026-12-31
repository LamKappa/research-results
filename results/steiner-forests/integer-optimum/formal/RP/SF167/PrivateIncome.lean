import RP.SF167.BothHalves
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

variable {p₀ : Finset V → ℚ} {c u₀ : ℚ}
    (hc : ActualClock g P F h Y T) (hr : r ∈ T)
    (hP : privateTime g P F r J)
    (h₀ : SingleIncome g P F T r J p₀ c u₀)
include hc hr hP h₀

theorem discount_total :
    (∑ U ∈ traffic g P F r J \ goodSites g P F T r J,p₀ U) ≥
      if count g P F r J ≤ 4 ∨ traffic g P F r J = goodSites g P F T r J
      then 0 else 4*u₀ := by
  obtain ⟨hlo,_,_,hh,hbase,_⟩ := h₀
  let A := traffic g P F r J
  let G := goodSites g P F T r J
  have hp : 0 ≤ Price.a/4+c/2 := by linarith only [hlo]
  split
  · exact sum_nonneg fun U hu => hp.trans (hbase U (mem_sdiff.mp hu).1)
  next hn =>
    have hg : G ⊆ A := filter_subset ..
    have hh' : (A \ G).Nonempty := by
      by_contra he
      exact hn (.inr (Subset.antisymm (sdiff_eq_empty_iff_subset.mp
        (not_nonempty_iff_eq_empty.mp he)) hg))
    obtain ⟨U,hu⟩ := hh'
    have h₂ : (2:ℚ) ≤ (A \ G).card := by
      exact_mod_cast two_cheap (oneAt hc hr hP (mem_sdiff.mp hu).1) hu
    have he := sum_le_sum (s:=A \ G) fun U hu => hbase U (mem_sdiff.mp hu).1
    rw [sum_const,nsmul_eq_mul] at he
    exact le_trans (by linarith only [hh] : 4*u₀≤2*(Price.a/4+c/2))
      ((mul_le_mul_of_nonneg_right h₂ hp).trans he)

theorem alone_paid (hp : lastAlone g P F T J) :
    2*Price.a+2*c ≤ ∑ U ∈ traffic g P F r J,p₀ U := by
  let A := traffic g P F r J
  let G := goodSites g P F T r J
  have hh : LastSeat g P F T J := by
    obtain ⟨q,hq,hp',he⟩ := id hp
    obtain ⟨W,hw⟩ := card_pos.mp (private_iff.mp hp').1
    have ho := oneAt hc hq hp' hw
    exact ⟨q,hq,W,(mem_filter.mp hw).1,ho,he,terminal hc hq hw ho he⟩
  rcases (occupied_two (private_iff.mp hP).1).eq_or_lt with he|hn
  · have hl := sum_le_sum (s:=A) fun _ hu =>
      h₀.2.2.2.2.2.2.1 _ hu (terminal hc hr hu (oneAt hc hr hP hu) he.symm)
    rw [sum_const,nsmul_eq_mul,show A.card=2 from he.symm,Nat.cast_ofNat] at hl
    exact (by rw [mul_add] at hl;exact hl)
  obtain ⟨X,W,hd,he,hX,hW⟩ := balanced hc hr hP hn hp
  have hl := one_side h₀ hh (show X ⊆ G by rw [show G=X∪W from he.symm];exact subset_union_left) hX
  have hr' := one_side h₀ hh (show W ⊆ G by rw [show G=X∪W from he.symm];exact subset_union_right) hW
  have hsum := add_le_add hl hr'
  rw [←sum_union hd,he] at hsum
  have hd₀ := discount_total hc hr hP h₀
  have ht := sum_sdiff (f:=p₀) (show G ⊆ A from filter_subset ..)
  by_cases ht' : count g P F r J ≤ 4
  · rw [ite_eq_left ht'] at hsum
    rw [ite_eq_left (Or.inl ht')] at hd₀
    linarith! only [ht,hsum,hd₀]
  by_cases he' : A=G
  · have h₅ : (5:ℚ) ≤ A.card := by
      exact_mod_cast (lt_of_not_ge ht' : 4 < count g P F r J)
    have hgood : ∀ U ∈ A,(Price.a+c)/2-u₀ ≤ p₀ U :=
      fun U hu => h₀.2.2.2.2.2.1 _ (he'.subset hu)
    have hn' := sum_le_sum (s:=A) hgood
    rw [sum_const,nsmul_eq_mul] at hn'
    have hx := h₀.2.2.1
    have hnn := h₀.2.1
    have ha := mul_le_mul_of_nonneg_right h₅
      (show 0 ≤ (Price.a+c)/2-u₀ by linarith only [hx,hnn])
    exact le_trans (by linarith only [hx] : 2*Price.a+2*c ≤ 5*((Price.a+c)/2-u₀)) (ha.trans hn')
  rw [ite_eq_right ht'] at hsum
  rw [ite_eq_right (not_or.mpr ⟨ht',he'⟩)] at hd₀
  linarith! only [ht,hsum,hd₀]
end
end R67.Era
