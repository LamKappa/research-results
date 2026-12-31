import RP.SF165.Stop.Compared
import RP.SF165.Stop.Shelter
import RP.SF165.Stop.FastProgram
import RP.SF165.Stop.Triples
import RP.SF167.Cuts

/-! The physical stopping algorithm and its deterministic comparison
for the very same scene and allocation used by the purchase branch.
All auxiliary graph prices and all scans are internal witnesses. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D] {k : ℕ}

theorem complete (hk : Band.Enough Band.shifts k)
    (g : Net V E D) (P F : Finset E) (h : History E)
    (hz : g.free ⊆ P) (hn : ¬g.serves P) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (Y : ℚ) (T : Finset (Era V E)) (K : Finset (TrialID V E))
    (b : Finset V → Crown V)
    (hs : Public.Scene g P F h (Public.seats g P h) (Public.award g P h)
      (Public.lastName g P h) Y T K)
    (ha : Public.Allocation g P F (Public.seats g P h) (Public.award g P h)
      (Public.lastName g P h) T b) :
    Clock.Evidence (2*g.volume h P) (g.bill F)
      (g.bill (stop g P h (Public.award g P h) (Public.priorityKey g P h) k))
      (Public.Meter.read g P F T (Public.lastName g P h) b) := by
  let p := Public.award g P h
  let r := Public.priorityKey g P h
  have hr : Priority g (points p) r P h (Public.seats g P h) p := Public.priority hh _
  have hT : g.volume h P ≤ g.bill F :=
    (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true F)
  have hp : (points p).Nonempty := by
    by_contra hn'
    have hc := total_points hr.roster
    rw [Units.mass,not_nonempty_iff_eq_empty.mp hn',sum_empty] at hc
    exact (mul_pos (by norm_num : (0:ℚ) < 2) (Public.starts hh hz hn)).ne hc
  obtain ⟨v,hv⟩ := hp
  obtain ⟨R,K',hb,hsh⟩ := Transfer.scene hs ha hf
  obtain ⟨w,m,hw⟩ := hb.synchronized
  exact support hh hr hk hT (Domain.compare (sound_input hr.roster r) hk hw hsh hv)

/-- Existence from the actual ordinary history. The comparison may be
any minimal completion. Its data enter neither the stopping procedure
nor its running time. -/
theorem realized (hk : Band.Enough Band.shifts k)
    (g : Net V E D) (P F : Finset E) (h : History E)
    (hz : g.free ⊆ P) (hn : ¬g.serves P) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) :
    ∃ Y T K b,
      Public.Scene g P F h (Public.seats g P h) (Public.award g P h)
        (Public.lastName g P h) Y T K ∧
      Public.Allocation g P F (Public.seats g P h) (Public.award g P h)
        (Public.lastName g P h) T b ∧
      Clock.Evidence (2*g.volume h P) (g.bill F)
        (g.bill (stop g P h (Public.award g P h) (Public.priorityKey g P h) k))
        (Public.Meter.read g P F T (Public.lastName g P h) b) := by
  let _ : Nonempty V := (Public.nonempty hn).2
  obtain ⟨Y,T,K,b,c,u,_⟩ := Public.compare_all hh hz hf.serves
  exact ⟨Y,T,K,b,c,u,complete hk g P F h hz hn hh hf Y T K b c u⟩

end
end R65.Stop
