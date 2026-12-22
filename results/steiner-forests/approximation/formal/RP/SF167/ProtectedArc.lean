import RP.SF167.LastTimeMark
namespace R67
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

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}


variable (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)

def guarded : Guard g P F T 2 where
  tie := fun J => (longRows g P F T J).card
  mark := fun t J K => ∃ i,Interest g P F h T J K t i
  due := by
    intro t J K hm
    obtain ⟨i,hs⟩ := hm
    obtain ⟨h₁,h₂,h₃⟩ := Interest.ordering hc hs
    exact ⟨h₁,h₂.lt_or_eq.imp id (fun he => ⟨he,by exact_mod_cast h₃⟩)⟩
  unique := by
    rintro _ _ _ _ _ ⟨_,h₁⟩ ⟨_,h₂⟩
    exact Interest.single hh h₁ h₂
  when := by
    rintro _ _ _ ⟨_,hs⟩
    exact hs.starts
  later := by
    rintro _ _ _ ⟨_,hs⟩ r hr ht ha U hu
    exact Interest.stays hc hs hr ht ha hu
  diff := by
    rintro _ _ _ ⟨_,hs⟩
    exact hs.diff

def extra (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (J J' : Finset V) :=
  J ≠ J' ∧ ∃ r ∈ T,∃ U ∈ g.active r.old,
    owners g P F (word g U)={J,J'} ∧ count g P F r J=2 ∧
      (count g P F r J'=2 ∨ 1 < g.x P h (word g U))

variable {p : Tour V}
include hc hh

theorem on_record (hp : traces g P F T p) (he : extra g P F h T J J') :
    contact p (guarded hc hh) J J' := by
  obtain ⟨hne,r,hr,U,hu,ho,h₂,hx⟩ := he
  have hj : J ∈ owners g P F (word g U) := by rw [ho];exact mem_insert_self ..
  have hj' : J' ∈ owners g P F (word g U) := by
    rw [ho];exact mem_insert_of_mem (mem_singleton_self _)
  have h₀ := active_at hj hu
  have h₁ := active_at hj' hu
  by_cases h : count g P F r J'=2
  · exact actual p _ hr hu ho hne ⟨h₀,h₂.le⟩ ⟨h₁,h.le⟩
      (both_present (hp J) hr (mem_filter.mpr ⟨hu,hj⟩) h₂)
      (both_present (hp J') hr (mem_filter.mpr ⟨hu,hj'⟩) h)
  obtain ⟨d,hd,ht,_⟩ := last_active hc ⟨r,hr,h₀⟩
  have hp' := appears_public hc hr hu
  have hx' := hx.resolve_left h
  obtain ⟨q,hq,h₃⟩ := concurrent hc hh hp' hx'
  have h₄ := lt_of_le_of_ne (occupied_two h₁) (Ne.symm h)
  exact .inr (.inl ⟨q.finish,word g U,hne,hp',hx',ho,
    ⟨d,last_iff.mpr ⟨hd,ht⟩⟩,fun _ hd => terminal_present hc hr hu hj h₂ hd,
    ⟨r,hr,h₂,h₄⟩,q,hq,rfl,h₃⟩)

theorem extra_thin [Nonempty V] : Thin univ (extra g P F h T) := by
  obtain ⟨w⟩ := coordinated hc
  have hb := w.ready (fun _ => false)
  apply (sparse hc hb (show 2≤3 by decide) (guarded hc hh)).weaken
  intro _ _ _ _ _ e
  exact .inl (on_record hc hh hb e)
end Tracks
end Season
end Era
end
end R67
