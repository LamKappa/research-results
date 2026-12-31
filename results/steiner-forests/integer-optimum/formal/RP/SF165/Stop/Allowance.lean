import RP.SF165.Stop.Interval
import RP.SF165.Stop.Occupancy

/-! Two uses of the single-point suffix lemma. The grantor is charged
only in its own unoccupied period. All other charges use the common
clipped nonleading budget of this same completion. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

variable (h : Field g N F K p rank a t o w m)
include h

theorem owner_time :
    2*m.area (fun n => ((owned g F K p a w m n).card:ℚ)) ≤ o.H2 + o.H3 := by
  rw [Mesh.area_count (g.parts F) (owned g F K p a w m)
    (fun _ _ => filter_subset _ _),mul_sum,← h.missing]
  apply sum_le_sum
  intro U hu
  refine le_trans ?_ (owner_double h hu)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Mesh.duration_mono fun _ _ hx => (mem_filter.mp hx).2

theorem positions :
    m.area (fun n => ((openSeat g F a m n).card:ℚ)) ≤ o.Ea + o.H2 + o.H3 := by
  rw [Mesh.area_count (g.parts F) (openSeat g F a m) (fun _ _ => filter_subset _ _)]
  refine le_trans (sum_le_sum ?_) h.allowance
  intro U hu
  rw [← Mesh.window (h.lead _ hu) (h.clip _ hu) (h.owners _ hu).lead_nn (h.owners _ hu).s_nn]
  exact Mesh.duration_mono fun _ _ hx => (mem_filter.mp hx).2

variable [QCode V]
theorem portal_time :
    2*m.area (fun n => ((exceptional g F K p a w m n).card:ℚ)) ≤
      o.Ea + o.H2 + o.H3 := by
  have he : 2*m.area (fun n => ((exceptional g F K p a w m n).card:ℚ)) ≤
      m.area (fun n => ((availableAt g F K p a m n).card:ℚ)) := by
    rw [Mesh.area_count univ (exceptional g F K p a w m)
      (fun _ _ => subset_univ _),Mesh.area_count univ (availableAt g F K p a m)
      (fun _ _ => subset_univ _),mul_sum]
    exact sum_le_sum fun x _ => portal_double h x
  refine he.trans (le_trans ?_ (positions h))
  apply Mesh.area_mono
  exact fun n _ => Nat.cast_le.mpr (qualification_bound h n)

end Layer

end
end R65.Stop
