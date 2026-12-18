import RP.SF85.Counts
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era.Season
variable [tune : Precision]
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


namespace Scene
variable (a : Scene g P F h Y T) {i : Mask D}

def seenAt (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V)
    (n : ℕ) (i : Mask D) : ℕ :=
  if h : ever g P F T J n then occurrences g P F h.choose J i else 0

include a in
theorem at_level (hr : r ∈ T) (hs : soloNow g P F r J) {n : ℕ}
    (hn : count g P F r J=n) (i : Mask D) :
    seenAt g P F T J n i = occurrences g P F r J i := by
  have he : ever g P F T J n := ⟨r,hr,hs,hn⟩
  rw [seenAt,dite_eq_left he]
  obtain ⟨hv,hs',hh⟩ := he.choose_spec
  exact a.identical hv hr hs' hs (hh.trans hn.symm) i

omit tune in
theorem seen_bound (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (n : ℕ) : ∑ i,seenAt g P F T J n i ≤ n := by
  by_cases he : ever g P F T J n
  · simp only [seenAt,dite_eq_left he,count_total,he.choose_spec.2.2,le_refl]
  · simp [seenAt,he]

include a
theorem at_least_one (h₂ : ever g P F T J 2) (h₃ : ever g P F T J 3) :
    1 ≤ seenAt g P F T J 3 (finalMask g P F T J) := by
  obtain ⟨q,hq,hq',h2⟩ := h₂
  obtain ⟨r,hr,hr',h3⟩ := h₃
  have ht : r.finish ≤ q.finish := by
    by_contra! hn
    have := count_mono (P:=P) (F:=F) (J:=J) (g:=g) (a.clock.nested hq hr hn.le).1
    omega
  have h₀ := a.common_bound hr hq (a.clock.nested hr hq ht).1 hr' hq'
  let j := finalMask g P F T J
  have hq₂ : occurrences g P F q J j=2 := by
    rw [occurrences,each,filter_true_of_mem (fun U hu =>
      a.pair_of_two hq hu h2 (a.singleton_owner hq hu hq'))]
    exact h2
  have hn : 1 ≤ occurrences g P F r J j := by
    have hx (i) (_ : i ∈ (univ:Finset (Mask D))) :
        occurrences g P F r J i + (if i=j then 2-occurrences g P F r J j else 0) ≤
        max (occurrences g P F r J i) (occurrences g P F q J i) := by
      split
      next h => subst i;omega
      next => omega
    have hh := sum_le_sum hx
    rw [sum_add_distrib,count_total,sum_ite_eq',ite_eq_left (mem_univ _)] at hh
    omega
  rw [a.at_level hr hr' h3];exact hn

def budgetPlaces (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V)
    (i : Mask D) :=
  max (seenAt g P F T J 4 i) (seenAt g P F T J 3 i)

theorem seats_four (he : ever g P F T J 2) :
    ∑ i ∈ (univ : Finset (Mask D)).erase (finalMask g P F T J),
       budgetPlaces g P F T J i ≤ 4 := by
  let j := finalMask g P F T J
  let f := budgetPlaces g P F T J
  have hle (n : ℕ) : ∑ i ∈ univ.erase j,seenAt g P F T J n i ≤ n :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (seen_bound g P F T J n)
  by_cases h₃ : ever g P F T J 3
  · by_cases h₄ : ever g P F T J 4
    · have hlast := at_least_one a he h₃
      have hj : 1 ≤ f j := hlast.trans (le_max_right ..)
      obtain ⟨r,hr,hs,h₄⟩ := h₄
      obtain ⟨q,hq,hp,h₃⟩ := h₃
      have ht : r.finish ≤ q.finish := by
        by_contra! hn
        have := count_mono (P:=P) (F:=F) (J:=J) (g:=g) (a.clock.nested hq hr hn.le).1
        omega
      have h := a.common_bound hr hq (a.clock.nested hr hq ht).1 hs hp
      have hf : ∑ i,f i ≤ 5 := by
        simp only [f,budgetPlaces,a.at_level hr hs h₄,a.at_level hq hp h₃]
        omega
      have h₁ := add_sum_erase univ f (mem_univ j)
      change ∑ i ∈ univ.erase j,f i ≤ 4
      omega
    · have hb (i) : f i = seenAt g P F T J 3 i := by
        have h0 : seenAt g P F T J 4 i=0 := dite_eq_right h₄
        exact max_eq_right (h0.trans_le (Nat.zero_le _))
      change ∑ i ∈ univ.erase j,f i ≤ 4
      simp only [hb];exact (hle 3).trans (by decide)
  · have hb (i) : f i = seenAt g P F T J 4 i := by
      have h0 : seenAt g P F T J 3 i=0 := dite_eq_right h₃
      exact max_eq_left (h0.trans_le (Nat.zero_le _))
    change ∑ i ∈ univ.erase j,f i ≤ 4
    simp only [hb];exact hle 4
end Scene

end Era.Season
end
end R85
