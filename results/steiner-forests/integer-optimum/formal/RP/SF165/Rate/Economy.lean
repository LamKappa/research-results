import RP.SF165.Rate.Tracks
import RP.SF165.Rate.ActionCosts

/-! Local consequences of the exact eligibility and of the per-position
caps. The coefficient vector refers to the same five exposure coordinates
as the node ledger. -/
namespace R65.Rate
open Cfg
variable {k : Kind} {s f : ℚ} {miss : Bool} {z : Action}

theorem Paid.secured (h : Paid k s f miss z) (hm : miss = false)
    (he : z.toSignal.eligible k = true) :
    floorv ≤ z.v ∧ doc+ex ≤ r*z.v ∧ ∀ {t : Role} {P : Plan}, Permits t P → P.z ≤ r*z.v := by
  have hf := h.range.2.2.2.2.2.1 hm he
  have hr := mul_le_mul_of_nonneg_left hf r_pos.le
  refine ⟨hf,(show doc+ex ≤ r*floorv by decide +kernel).trans hr,?_⟩
  intro t P hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu,_⟩ := hp.shape
  exact hu.trans hr

theorem Paid.reserve (h : Paid k s f miss z) (hm : miss = false) (real : Bool) :
    let P := z.plan real
    (P.z+P.U+P.ell)/2+P.far ≤ r*z.v+σ := by
  have hp := (h.plans real).shape
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr,_⟩ := hp
  dsimp
  linarith only [h.receive hm real,hr]

theorem Paid.notified_idle (h : Paid k s f miss z) (hn : z.notify = true) :
    (z.plan true).c + doc+ex ≤ r*z.v+(z.plan true).x+σ := by
  cases e : miss
  · exact h.tap e hn
  rw [h.absent e true]
  have hv := mul_nonneg r_pos.le (h.range.1.trans h.range.2.1)
  change 0 + doc+ex ≤ r*z.v+(doc+ex)+σ
  linarith only [hv,show 0 ≤ σ by decide +kernel]

theorem paid_tracks (u : Exposure) :
    0 ≤ u.tracks ∧ u.tracks ≤ 2*due*u.D ∧
      u.tracks ≤ rate*(u.X+2*u.Ep+2*u.Ea+2*u.H2+3*u.H3) := by
  obtain ⟨_,x,p,a,b,c⟩ := u.nonneg
  unfold Exposure.tracks Exposure.D
  rw [min_eq_right (by decide +kernel : 2*due ≤ 3*rate)]
  norm_num [doc,due,rate]
  constructor
  · linarith only [x,p,a,b,c]
  constructor <;> linarith only [x,p,a,b,c]

end R65.Rate
