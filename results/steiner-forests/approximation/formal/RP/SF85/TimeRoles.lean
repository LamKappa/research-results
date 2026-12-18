import RP.SF85.SplitQuotas
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}


variable [tune : Precision]
namespace Scene
variable (a : Scene g P F h Y T)

def triplesAt (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (r : Era V E)
    (i : Mask D) := (owners g P F i).filter fun J =>
  late3 g P F T r J

def fronts (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (r : Era V E)
    (i : Mask D) := (owners g P F i).filter fun J =>
  count g P F r J≠2 ∧ prior g P F T r J

omit tune in
theorem allowed_chairs (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (i : Mask D) :
    amount2 g P F r i+amount3 g P F T r i+(fronts g P F T r i).card ≤ (owners g P F i).card := by
  have h1 : Disjoint (doublesAt g P F r i) (triplesAt g P F T r i) := by
    refine disjoint_left.mpr ?_
    intro J h₂ h₃
    have h₁ := (mem_filter.mp h₂).2
    have h := (mem_filter.mp h₃).2.1
    omega
  have h2 : Disjoint (doublesAt g P F r i ∪ triplesAt g P F T r i) (fronts g P F T r i) := by
    refine disjoint_left.mpr ?_
    intro J h h0
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h0
    rcases mem_union.mp h with h|h
    · exact h₁ (mem_filter.mp h).2
    exact (mem_filter.mp h).2.2.2 h₂
  have hs := card_le_card (union_subset
    (union_subset (show doublesAt g P F r i ⊆ owners g P F i from filter_subset ..)
      (show triplesAt g P F T r i ⊆ owners g P F i from filter_subset ..))
    (show fronts g P F T r i ⊆ owners g P F i from filter_subset ..))
  rw [card_union_of_disjoint h2,card_union_of_disjoint h1] at hs
  exact hs

include a in
theorem unique_advance (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    (fronts g P F T r (word g U)).card ≤ 1 := by
  have hs := users_present a.clock hr hu
  refine card_le_one.mpr ?_
  intro J h₁ K h₂
  obtain ⟨hi,_,ha⟩ := mem_filter.mp h₁
  obtain ⟨hj,_,hb⟩ := mem_filter.mp h₂
  exact unique_prior a.clock hr (hs hi) (hs hj) ha hb


def requested (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (i : Mask D) :=
  ∃ J ∈ owners g P F i,supportAt g P F T r J

omit tune in
theorem combined (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (i : Mask D) :
    amount2 g P F r i+amount3 g P F T r i ≤ (owners g P F i).card :=
  (Nat.le_add_right ..).trans (allowed_chairs ..)

theorem at_one (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hk : ¬a.known (word g U)) :
    amount2 g P F r (word g U)+amount3 g P F T r (word g U) < (owners g P F (word g U)).card := by
  have hl : ∃ J ∈ owners g P F (word g U),3<count g P F r J := by
    by_contra! h₀
    exact hk (fun J hj => ⟨_,hr,_,hu,rfl,(h₀ J hj).trans
      (((by decide : 3≤10).trans big).trans (a.low _))⟩)
  obtain ⟨J,hj,hg⟩ := hl
  let i := word g U
  let A := doublesAt g P F r i
  let B := triplesAt g P F T r i
  have ht : A ∪ B ⊂ owners g P F i := by
    refine ⟨union_subset (filter_subset ..) (filter_subset ..),?_⟩
    intro hh
    rcases mem_union.mp (hh hj) with h|h
    · have := (mem_filter.mp h).2;omega
    have := (mem_filter.mp h).2.1;omega
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro _ h₁ h₂
    have hx := (mem_filter.mp h₁).2
    have hy := (mem_filter.mp h₂).2.1
    omega
  have hx := card_lt_card ht
  rw [card_union_of_disjoint hd] at hx
  exact hx

omit tune in
theorem no_requirement {i : Mask D} (ht : ¬requested g P F T r i) :
    amount3 g P F T r i=0 := by
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun J hj =>
    ht ⟨J,(mem_filter.mp hj).1,.inr (mem_filter.mp hj).2⟩
end Scene

end Season
end Era
end
end R85
