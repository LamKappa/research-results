import RP.SF167.PureLedger
namespace R67.Era
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {i j : Mask D} {J K U W : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}


def groupSize (g : Net V E D) (P F : Finset E) (b : Occ V E) :=
  (presentOwners g P F b.1 (holder g b.1 b.2)).card

def aliveOwners (g : Net V E D) (P F : Finset E) (t : Era V E) :=
  univ.filter fun J => 0 < count g P F t J

def longWait (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (t : Era V E) (J : Finset V) :=
  2<count g P F t J ∧ chosenLast g P F h T J

variable (hc : ActualClock g P F h Y T) (ht : t ∈ T)

theorem present_at : J ∈ presentOwners g P F t C ↔
    0<count g P F t J ∧ chamber g t J=C := by simp [presentOwners]

include hc ht
theorem as_group (hJ : J ∈ aliveOwners g P F t) : chamber g t J ∈ clusters g t := by
  obtain ⟨d,h₁,h₂⟩ := occupied_iff.mp (mem_filter.mp hJ).2
  rw [←h₁,chamber_group hc ht]
  exact in_cluster (hc.sound _ ht) h₂

theorem split_chambers (f : Finset V → ℚ) :
    (∑ C ∈ clusters g t, ∑ J ∈ presentOwners g P F t C, f J) =
      ∑ J ∈ aliveOwners g P F t,f J := by
  have hs (C : Finset V) : presentOwners g P F t C =
      (aliveOwners g P F t).filter (fun J => chamber g t J=C) := by
    ext J; simp [aliveOwners,present_at]
  simp_rw [hs]
  exact sum_fiberwise_of_maps_to (fun _ h => as_group hc ht h) _

theorem at_least_one (hC : C ∈ clusters g t) : (presentOwners g P F t C).Nonempty := by
  obtain ⟨d,hw,he⟩ := Era.attached (hc.sound _ ht) hC
  exact ⟨_,present_at.mpr ⟨occupied_iff.mpr ⟨d,rfl,hw⟩,(chamber_group hc ht d).trans he⟩⟩

theorem beneath (hu : U ∈ g.active t.old) :
    owners g P F (word g U) ⊆ presentOwners g P F t (holder g t U) :=
  fun _ hj => present_at.mpr (post_owner hc ht hu hj)

theorem future_witness (hJ : longWait g P F h T t J) :
    ∃ q ∈ T,t.finish < q.finish ∧ privateTime g P F q J := by
  obtain ⟨hJ,⟨q,hq,hp,h₂⟩,_⟩ := hJ
  refine ⟨q,hq,lt_of_not_ge ?_,hp⟩
  intro hle
  exact hJ.not_ge ((count_mono (hc.nested hq ht hle).1).trans_eq h₂)

theorem isolated_later {L : Finset V}
    (hJ : longWait g P F h T t J) (hL : longWait g P F h T t L)
    (he : chamber g t J=chamber g t L) : J=L := by
  obtain ⟨q,hq,h₀,h₁⟩ := future_witness hc ht hJ
  obtain ⟨z,hz,h₂,h₃⟩ := future_witness hc ht hL
  rcases le_total q.finish z.finish with h|h
  · have hl := (private_iff.mp h₃).1.trans_le (count_mono (hc.nested hq hz h).1)
    exact ((private_iff.mp h₁).2 L hl (meet_stays hc ht hq h₀.le he.symm)).symm
  have hl := (private_iff.mp h₁).1.trans_le (count_mono (hc.nested hz hq h).1)
  exact (private_iff.mp h₃).2 J hl (meet_stays hc ht hz h₂.le he)

theorem one_future {S : Finset (Finset V)} (hs : S ⊆ presentOwners g P F t C) :
    (S.filter (longWait g P F h T t)).card ≤ 1 := by
  apply card_le_one.mpr
  intro J hJ L hL
  obtain ⟨hJ,h₁⟩ := mem_filter.mp hJ
  obtain ⟨hL,h₂⟩ := mem_filter.mp hL
  exact isolated_later hc ht h₁ h₂ ((present_at.mp (hs hJ)).2.trans
    (present_at.mp (hs hL)).2.symm)
end
end R67.Era
