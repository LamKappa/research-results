import RP.SF85.MatchedSlots
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


def working (g : Net V E D) (P F : Finset E) (r : Era V E) :=
  univ.filter (fun J => 0 < count g P F r J)

def attending (g : Net V E D) (P F : Finset E) (r : Era V E) (C : Finset V) :=
  (working g P F r).filter (fun J => chamber g r J=C)

def participants (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :=
  attending g P F r (chamber g r J)

def soloNow (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :=
  (participants g P F r J).card=1

def phase (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :=
  soloNow g P F r J ∧ (count g P F r J=2 ∨ count g P F r J=3)

def prior (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (r : Era V E) (J : Finset V) :=
  ∃ q ∈ T,r.finish ≤ q.finish ∧ phase g P F q J

def ever (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (n : ℕ) :=
  ∃ r ∈ T,soloNow g P F r J ∧ count g P F r J=n

theorem working_iff : J ∈ working g P F r ↔ 0 < count g P F r J :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem attending_iff : J ∈ attending g P F r C ↔
    0 < count g P F r J ∧ chamber g r J=C := by
  rw [attending,mem_filter,working_iff]

theorem attending_defined (hJ : J ∈ attending g P F r C) :
    participants g P F r J=attending g P F r C := by
  rw [participants,(attending_iff.mp hJ).2]

theorem attends_self (hJ : 0 < count g P F r J) : J ∈ participants g P F r J :=
  attending_iff.mpr ⟨hJ,rfl⟩

theorem present_party (hJ : J ∈ working g P F r) (hs : soloNow g P F r J)
    (hJ' : J' ∈ working g P F r) (he : chamber g r J=chamber g r J') : J=J' :=
  card_le_one.mp hs.le _ (attends_self (working_iff.mp hJ)) _
    (attending_iff.mpr ⟨working_iff.mp hJ',he.symm⟩)

omit [Fintype D] in
theorem group_persists (h1 : r.cmp ⊆ q.cmp) (he : chamber g r J=chamber g r J') :
    chamber g q J=chamber g q J' :=
  Subset.antisymm (chamber_mono h1 he.subset) (chamber_mono h1 he.symm.subset)

include hc
theorem in_class (hr : r ∈ T) (hj : 0 < count g P F r J) :
    chamber g r J ∈ clusters g r := by
  obtain ⟨d,rfl,hd⟩ := occupied_iff.mp hj
  rw [chamber_group hc hr]
  exact in_cluster (hc.sound _ hr) hd

theorem class_active (hr : r ∈ T) (hC : C ∈ clusters g r) :
    (attending g P F r C).Nonempty := by
  obtain ⟨d,hd,he⟩ := attached (hc.sound _ hr) hC
  exact ⟨g.target P F d,attending_iff.mpr ⟨occupied_iff.mpr ⟨_,rfl,hd⟩,
    (chamber_group hc hr _).trans he⟩⟩

theorem by_actor (hr : r ∈ T) (f : Finset V → ℚ) :
    (∑ J ∈ working g P F r,f J) =
      ∑ C ∈ clusters g r, ∑ J ∈ attending g P F r C, f J :=
  (sum_fiberwise_of_maps_to (g:=chamber g r) (s:=working g P F r)
    (t:=clusters g r) (fun _ hj => in_class hc hr (working_iff.mp hj)) f).symm

theorem users_present (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    owners g P F (word g U) ⊆ attending g P F r (holder g r U) :=
  fun _ hj => attending_iff.mpr (post_owner hc hr hu hj)

theorem seats_of (hr : r ∈ T) (hu : U ∈ traffic g P F r J) :
    J ∈ working g P F r ∧ owners g P F (word g U) ⊆ participants g P F r J := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hu
  have hs := users_present hc hr ha
  rw [attending_defined (hs hb),working_iff]
  exact ⟨(attending_iff.mp (hs hb)).1,hs⟩

theorem actors_before (hr : r ∈ T) (hq : q ∈ T)
    (hz : r.finish ≤ q.finish) (hj : J ∈ working g P F q) : J ∈ working g P F r :=
  working_iff.mpr ((working_iff.mp hj).trans_le (count_mono (hc.nested hr hq hz).1))

theorem unique_stage (hj : J ∈ attending g P F r C) (hj' : J' ∈ attending g P F r C)
    (hr : r ∈ T) (hq : q ∈ T) (ht : r.finish ≤ q.finish) (h1 : phase g P F q J)
    (hz : z ∈ T) (h2 : phase g P F z J') (h3 : q.finish ≤ z.finish) : J=J' := by
  have hq' : J ∈ working g P F q := working_iff.mpr (by rcases h1.2 with h|h <;> omega)
  have hz' : J' ∈ working g P F z := working_iff.mpr (by rcases h2.2 with h|h <;> omega)
  exact present_party hq' h1.1 (actors_before hc hq hz h3 hz')
    (group_persists (hc.nested hr hq ht).2
      ((attending_iff.mp hj).2.trans (attending_iff.mp hj').2.symm))

theorem unique_prior (hr : r ∈ T) (hj : J ∈ attending g P F r C)
    (hj' : J' ∈ attending g P F r C)
    (h₁ : prior g P F T r J) (h₂ : prior g P F T r J') : J=J' := by
  obtain ⟨q,hq,ht,hp⟩ := h₁
  obtain ⟨z,hz,ht',hp'⟩ := h₂
  rcases le_total q.finish z.finish with h|h
  · exact unique_stage hc hj hj' hr hq ht hp hz hp' h
  · exact (unique_stage hc hj' hj hr hz ht' hp' hq hp h).symm
end Era
end
end R85
