import Word3.SetupMatrix
import Word3.RankStamp
import Word3.RankCarryResult

/-! A single job uses the same three lists of primary positions, the
same origin and the same fixed rank order as the dense and sparse paths. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Setup
open Ram Source Trie Probe.Axes Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
open Carry
variable (x : Prepare.Data T w) (q : Pattern (Scale.internal κ x.n))

def job : Job p rankOrder :=
  ⟨x.inst,x.n,κ,w,Scale.base κ,Scale.internal κ x.n,q,
    highRows p m x.copies,lowRows p m x.copies,tailRows p m x.copies,
    x.bits,x.cells,x.copies⟩

theorem job_valid : (job x q).Valid := by
  have z := Scale.size_ok T.cfg x.large x.ok
  have hi : Rank.Raw.Count (Scale.base κ) (4*x.n^κ) (Scale.internal κ x.n) :=
    ⟨.inr z.small,z.big⟩
  constructor
  · exact x.ok
  · exact z.base
  · exact z.prime
  · dsimp only [job];exact hi
  · exact (by decide : 0 < rankOrder)

theorem local_list {N : Prepare.Data T w → ℕ} {v : (u : Prepare.Data T w) → Fin (N u) → ℤ}
    (m : Store) (i : ℕ) (g : ColReady (N:=N) i v x m) :
    Primaries (Relocate.view (ranks x) m) (header rankOrder+i) (reps rankOrder+i*x.n)
      (v x) := by
  exact ⟨g.1,fun j => by rw [Relocate.view,←Nat.add_assoc];exact g.2 j⟩

structure Control (x : Prepare.Data T w) (q : Pattern (Scale.internal κ x.n)) (m₀ : Store) :
    Prop where
  carry : m₀ (totals 3 x) = Rank.Raw.bits q
  high : m₀ (totals 4 x) = highRows p m x.copies
  middle : m₀ (totals 5 x) = lowRows p m x.copies
  tail : m₀ (totals 6 x) = tailRows p m x.copies
  levels : m₀ (totals 7 x) = x.bits
  matrixBase : m₀ (totals 13 x) = matrix rankOrder x.n x.inst
  matrixWords : m₀ (totals 14 x) = x.cells
  blocks : m₀ (totals 19 x) = x.copies

theorem given {u : Store} (h : common x u) (c : Control x q u) :
    (job x q).Given (Relocate.view (ranks x) u) := by
  dsimp only [job,Job.Given]
  change Input (Relocate.view (ranks x) u) x.inst x.n rankOrder (highRows p m x.copies)
    (lowRows p m x.copies) (tailRows p m x.copies) x.bits x.cells q ∧
    u (totals 19 x) = x.copies
  obtain ⟨a,b,d⟩ := h.2.1.2
  refine ⟨⟨?_,?_,?_,c.carry,c.high,c.middle,c.tail,c.levels,c.matrixBase,c.matrixWords⟩,c.blocks⟩
  · simpa only [Nat.zero_mul,Nat.add_zero] using local_list x u 0 a
  · simpa only [Nat.one_mul] using local_list x u 1 b
  · exact local_list x u 2 d

theorem local_shifts {u : Store} (h : common x u) :
    Schedule.Stored (Relocate.view (ranks x) u) (job x q).M (candidate T.block x.copies) := by
  intro i j
  rw [Relocate.view,←Nat.add_assoc,←Nat.add_assoc]
  exact h.2.2 i j

def gap (x : Prepare.Data T w) (a : ℕ) :=
  totals 3 x ≤ a ∧ a < listAt 0 x

theorem common_keep {u v : Store} (h : common x u)
    (e : ∀ a, ¬gap x a → v a = u a) : common x v := by
  have before := (bank_le x).trans (header_low x 3)
  have low : listAt 0 x ≤ coeff x :=
    (seq_at x (by decide : 0 ≤ 3)).trans (limit_place x)
  have col {N : Prepare.Data T w → ℕ} {f : (u : Prepare.Data T w) → Fin (N u) → ℤ}
      {i : ℕ} (hi : i < 3) (b : ColReady i f x u) : ColReady i f x v := by
    refine ⟨(e _ ?_).trans b.1,fun j => (e _ ?_).trans (b.2 j)⟩
    · unfold gap totals;omega
    · have h₀ := seq_at x (Nat.zero_le i)
      unfold gap;omega
  refine ⟨stable T w 7 h.1 (fun _ _ lt => e _ (by unfold gap;omega)),
    ⟨rep_live T w h.2.1.1 (fun _ _ lt => e _ (by have := header_low x 3;unfold gap;omega)),
      col (by decide) h.2.1.2.1,col (by decide) h.2.1.2.2.1,col (by decide) h.2.1.2.2.2⟩,?_⟩
  intro i j
  exact (e _ (by unfold gap;omega)).trans (h.2.2 i j)

end Word3.Setup
