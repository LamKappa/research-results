import BOne.InitialTables
import Word3.RankStamp
import Word3.RankCarryResult

/-! Adapted from Word3/Given.lean, with zero auxiliary levels and
zero cells reserved for the former shift matrix. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1050000
namespace BOne.Setup
open Word3 Word3.Ram Word3.Source Word3.Trie Word3.Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Rig κ p m k}
open Word3.Carry
variable (x : Data T w) (q : Pattern x.dim)

abbrev job := (x.turn q).job
theorem job_valid : (job x q).Valid := (x.turn q).valid

theorem local_list {N : Data T w → ℕ} {v : (u : Data T w) → Fin (N u) → ℤ}
    (m : Store) (i : ℕ) (g : ColReady (N:=N) i v x m) :
    Primaries (Relocate.view (ranks x) m) (header Size.order+i) (reps Size.order+i*x.n)
      (v x) := by
  exact ⟨g.1,fun j => by rw [Relocate.view,←Nat.add_assoc];exact g.2 j⟩

structure Control (x : Data T w) (q : Pattern x.dim) (y : Store) : Prop where
  carry : y (totals 3 x) = Rank.Raw.bits q
  high : y (totals 4 x) = Size.high m x.copies
  middle : y (totals 5 x) = Size.middle m x.copies
  tail : y (totals 6 x) = Size.rest m x.copies
  levels : y (totals 7 x) = x.bits
  matrixBase : y (totals 13 x) = matrix Size.order x.n x.inst
  matrixWords : y (totals 14 x) = x.cells
  blocks : y (totals 19 x) = x.copies

theorem given {u : Store} (h : common x u) (c : Control x q u) :
    (job x q).Given (Relocate.view (ranks x) u) := by
  change Input (Relocate.view (ranks x) u) x.inst x.n Size.order (Size.high m x.copies)
    (Size.middle m x.copies) (Size.rest m x.copies) x.bits x.cells q ∧
    u (totals 19 x) = x.copies
  obtain ⟨a,b,d⟩ := h.2.2
  refine ⟨⟨?_,?_,?_,c.carry,c.high,c.middle,c.tail,c.levels,c.matrixBase,c.matrixWords⟩,c.blocks⟩
  · simpa only [Nat.zero_mul,Nat.add_zero] using local_list x u 0 a
  · simpa only [Nat.one_mul] using local_list x u 1 b
  · exact local_list x u 2 d

def gap (x : Data T w) (a : ℕ) := totals 3 x ≤ a ∧ a < listAt 0 x

theorem common_keep {u v : Store} (h : common x u)
    (e : ∀ a, ¬gap x a → v a = u a) : common x v := by
  have before := (bank_le x).trans (header_low x 3)
  have col {N : Data T w → ℕ} {f : (u : Data T w) → Fin (N u) → ℤ}
      {i : ℕ} (hi : i < 3) (b : ColReady i f x u) : ColReady i f x v := by
    refine ⟨(e _ ?_).trans b.1,fun j => (e _ ?_).trans (b.2 j)⟩
    · unfold gap totals;omega
    · have h₀ := seq_at x (Nat.zero_le i)
      unfold gap;omega
  exact ⟨stable T w 7 h.1 (fun _ _ lt => e _ (by unfold gap;omega)),
    rep_live T w h.2.1 (fun _ _ lt => e _ (by have := header_low x 3;unfold gap;omega)),
    col (by decide) h.2.2.1,col (by decide) h.2.2.2.1,col (by decide) h.2.2.2.2⟩

end BOne.Setup
