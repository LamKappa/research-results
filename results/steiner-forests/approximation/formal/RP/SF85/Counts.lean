import RP.SF85.Children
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

def each (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) (i : Mask D) :=
  (traffic g P F r J).filter (fun U => word g U=i)

def occurrences (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V)
    (i : Mask D) := (each g P F r J i).card

def ups (g : Net V E D) (P F : Finset E) (r q : Era V E) (J : Finset V) :=
  (traffic g P F q J).filter fun W => 1 < (preSeats g P F r J W).card

omit tune in
theorem count_total (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :
    ∑ i, occurrences g P F r J i = count g P F r J := by
  simp only [occurrences,each,count,sum_card_fiberwise_eq_card_filter]
  simp

omit tune in
theorem ups_bound (ho : r.old ⊆ q.old) (J : Finset V) (P F : Finset E) :
    count g P F q J + (ups g P F r q J).card ≤ count g P F r J := by
  have hs (W) (hw : W ∈ traffic g P F q J) :
      1+(if 1 < (preSeats g P F r J W).card then 1 else 0) ≤ (preSeats g P F r J W).card := by
    have h₀ := card_pos.mpr (prior_seat ho hw)
    split <;> omega
  have h1 := sum_le_sum hs
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole] at h1
  exact h1.trans (carried (Subset.refl _) _ (fun _ _ => filter_subset _ _))

include a
theorem unchanged (hr : r ∈ T) (hq : q ∈ T) (ho : r.old ⊆ q.old)
    (hs : soloNow g P F r J) (hp : soloNow g P F q J) (i : Mask D) :
    occurrences g P F q J i ≤ occurrences g P F r J i +
      ((ups g P F r q J).filter fun U => word g U=i).card := by
  let A := each g P F q J i
  let B := ups g P F r q J
  have eq : A ∩ B = B.filter fun U => word g U=i := by
    ext U;simp [A,B,each,ups,and_left_comm,and_assoc,and_comm]
  have hsub : A \ B ⊆ traffic g P F q J := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
  have h1 (W) (hw : W ∈ A \ B) : preSeats g P F r J W ⊆ each g P F r J i := by
    have hn : ¬ 1 < (preSeats g P F r J W).card :=
      fun hx => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hsub hw,hx⟩)
    intro U hu
    have he : preSeats g P F r J W={U} :=
      eq_singleton_iff_unique_mem.mpr ⟨hu,fun _ h => card_le_one.mp (le_of_not_gt hn) _ h _ hu⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1,
      (a.inherited hr hq ho (hsub hw) hs hp he).trans
        (mem_filter.mp (mem_sdiff.mp hw).1).2⟩
  have h₂ : (A \ B).card ≤ (each g P F r J i).card := by
    have hx := sum_le_sum (s:=A \ B) (fun x h => (show 1 ≤ (preSeats g P F r J x).card from card_pos.mpr (prior_seat ho (hsub h))))
    have hy := carried hsub _ h1
    have hh : (A \ B).card = ∑ _ ∈ A \ B, (1:ℕ) := by simp
    exact hh.trans_le (hx.trans hy)
  have heq := card_sdiff_add_card_inter A B
  rw [eq] at heq
  change A.card ≤ _ + (B.filter _).card
  exact heq.symm.trans_le (Nat.add_le_add_right h₂ _)

theorem common_bound (hr : r ∈ T) (hq : q ∈ T) (ho : r.old ⊆ q.old)
    (hs : soloNow g P F r J) (hp : soloNow g P F q J) :
    (∑ i,max (occurrences g P F r J i) (occurrences g P F q J i)) + count g P F q J
       ≤ 2*count g P F r J := by
  have hk := sum_le_sum (s:=univ) fun i _ =>
    max_le (Nat.le_add_right _ _) (a.unchanged hr hq ho hs hp i)
  rw [sum_add_distrib,count_total,sum_card_fiberwise_eq_card_filter] at hk
  simp only [mem_univ,filter_true_of_mem,implies_true] at hk
  have hh := ups_bound (g:=g) ho J P F
  omega

theorem identical (hr : r ∈ T) (hq : q ∈ T)
    (hs : soloNow g P F r J) (hp : soloNow g P F q J)
    (he : count g P F r J=count g P F q J) (i : Mask D) :
    occurrences g P F r J i=occurrences g P F q J i := by
  have bound (r q : Era V E) (hr : r ∈ T) (hq : q ∈ T)
      (hs : soloNow g P F r J) (hp : soloNow g P F q J) (hm : r.finish ≤ q.finish)
      (he : count g P F r J=count g P F q J) :
      occurrences g P F r J i=occurrences g P F q J i := by
    have ho := (a.clock.nested hr hq hm).1
    have hx := ups_bound (g:=g) ho J P F
    have hz : ups g P F r q J = ∅ := card_eq_zero.mp (by omega)
    have l (j) (_ : j ∈ (univ : Finset (Mask D))) :
        occurrences g P F q J j ≤ occurrences g P F r J j := by
      have hu := a.unchanged hr hq ho hs hp j
      simpa [hz] using hu
    refine ((sum_eq_sum_iff_of_le l).mp ?_ i (mem_univ _)).symm
    rw [count_total,count_total,he]
  rcases le_total r.finish q.finish with h₁|h₁
  · exact bound r q hr hq hs hp h₁ he
  · exact (bound q r hq hr hp hs h₁ he.symm).symm
end Scene

end Era.Season
end
end R85
