import RP.SF165.Public.Choice
import RP.SF165.Public.Scene
import RP.SF165.Public.Finish
namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}
variable {T : Finset (Era V E)} {r q : Era V E} {Y : ℚ}
    {Z L K : Finset (TrialID V E)} {a : TrialID V E} {W J : Finset V}

variable [Fintype D]
open Stop
namespace Scene
variable (c : Scene g P F h S p ρ Y T K)
include c

theorem present (hr : r ∈ T) : x ∈ r.names ↔ 2*r.start < p x := by
  rw [c.total]
  exact paid_iff c.clock (c.held _) hr

theorem alive (hr : r ∈ T) (hx : x ∈ r.names) : 0 < p x := (c.positive _).mp (c.old hr hx)

theorem on_high (hr : r ∈ T) (hx : p x = peak p U) (hy : y ∈ U) (hm : y ∈ r.names) :
    x ∈ r.names := (c.present hr).mpr (((c.present hr).mp hm).trans_le
      ((le_peak p hy).trans_eq hx.symm))

theorem before_seat (hr : r ∈ T) (hx : x ∈ r.names) : 2*r.finish ≤ p x := by
  rw [c.total]
  exact paid c.clock (c.held x) hr hx

theorem crown (hu : U ∈ g.parts (P ∪ F)) :
    ∃ a, Hold S p (rank g ρ) U a := by
  have he := c.positive
  rw [c.first] at he ⊢
  exact hold_owner c.served c.start c.nn he hu

theorem peak_height (U : Finset V) :
    peak p U = height T (fun r => (r.names ∩ U).Nonempty) := by
  by_cases hU : U.Nonempty
  · obtain ⟨v,hv,hv'⟩ := peak_owner c.nn hU
    rw [← hv',c.total]
    apply same
    intro r hr
    constructor
    · exact fun h => ⟨v,mem_inter.mpr ⟨h,hv⟩⟩
    rintro ⟨y,hy⟩
    exact c.on_high hr hv' (mem_inter.mp hy).2 (mem_inter.mp hy).1
  · rw [not_nonempty_iff_eq_empty.mp hU]
    simp [peak,height]

theorem atPeak (hr : r ∈ T) :
    (r.names ∩ U).Nonempty ↔ 2*r.start < peak p U := by
  rw [c.peak_height]
  apply paid_iff c.clock _ hr
  intro a ha b hb hl hm
  exact hm.mono (inter_subset_inter (c.earlier ha hb hl) (Subset.refl _))

end Scene
end
end R65.Public
