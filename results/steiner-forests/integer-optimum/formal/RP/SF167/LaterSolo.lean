import RP.SF167.PairPriority
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}


def retained (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (J : Finset V) :=
  LastSeat g P F T J ∧ ε*age g P F T J ≤ g.publicTime P h (finalMask g P F T J)

def presentOwners (g : Net V E D) (P F : Finset E) (r : Era V E) (C : Finset V) :=
  univ.filter fun J => 0 < count g P F r J ∧ chamber g r J=C
def privateTime (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :=
  presentOwners g P F r (chamber g r J) = {J}

theorem private_iff : privateTime g P F r J ↔
    0 < count g P F r J ∧ ∀ K, 0 < count g P F r K → chamber g r K=chamber g r J → K=J := by
  constructor
  · intro hp
    have hm : J ∈ presentOwners g P F r (chamber g r J) := hp.symm ▸ mem_singleton_self _
    refine ⟨(mem_filter.mp hm).2.1,?_⟩
    intro K hK hh
    have hy : K ∈ presentOwners g P F r (chamber g r J) :=
      mem_filter.mpr ⟨mem_univ _,hK,hh⟩
    exact mem_singleton.mp (hp ▸ hy)
  rintro ⟨hJ,h₁⟩
  ext K
  simp only [presentOwners,mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun h => h₁ _ h.1 h.2,by rintro rfl;exact ⟨hJ,rfl⟩⟩

def lastAlone (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  ∃ r ∈ T, privateTime g P F r J ∧ count g P F r J=2
def chosenLast (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (J : Finset V) :=
  lastAlone g P F T J ∧ ε*age g P F T J ≤ g.publicTime P h (finalMask g P F T J)
variable (hc : ActualClock g P F h Y T)
include hc

theorem oneAt (hr : r ∈ T) (hp : privateTime g P F r J)
    (hu : U ∈ traffic g P F r J) : owners g P F (word g U)={J} := by
  obtain ⟨hu,hj⟩ := mem_filter.mp hu
  have hC := (post_owner hc hr hu hj).2
  exact Subset.antisymm (fun K h =>
    mem_singleton.mpr ((private_iff.mp hp).2 K (post_owner hc hr hu h).1
      ((post_owner hc hr hu h).2.trans hC.symm))) (singleton_subset_iff.mpr hj)

theorem terminal (hr : r ∈ T) (hu : U ∈ traffic g P F r J)
    (ho : owners g P F (word g U)={J}) (hn : count g P F r J=2) :
    word g U=finalMask g P F T J := by
  obtain ⟨hu,hj⟩ := mem_filter.mp hu
  rw [←two_rows hc hr hu hj hn]
  funext d
  by_cases hd : word g U d=0
  · simp [Net.isolate,hd]
  simp [Net.isolate,private_name ho hd]

theorem qualified (hs : chosenLast g P F h T J) : retained g P F h T J := by
  obtain ⟨⟨r,hr,hp,h₂⟩,he⟩ := hs
  obtain ⟨U,hu⟩ := card_pos.mp (private_iff.mp hp).1
  have ho := oneAt hc hr hp hu
  exact ⟨⟨r,hr,U,(mem_filter.mp hu).1,ho,h₂,terminal hc hr hu ho h₂⟩,he⟩

omit [Fintype D] in
theorem meet_stays (hr : r ∈ T) (hq : q ∈ T) (ht : r.finish ≤ q.finish)
    (he : chamber g r J=chamber g r J') : chamber g q J=chamber g q J' :=
  Subset.antisymm (chamber_mono (hc.nested hr hq ht).2 he.subset)
    (chamber_mono (hc.nested hr hq ht).2 he.symm.subset)

theorem same_room (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : owners g P F (word g U)={J,J'}) : chamber g r J = chamber g r J' :=
  (post_owner hc hr hu (show J ∈ owners g P F (word g U) by rw [he];simp)).2.trans
    (post_owner hc hr hu (show J' ∈ owners g P F (word g U) by rw [he];simp)).2.symm

end
end R67.Era
