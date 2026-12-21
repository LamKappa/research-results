import Word3.RankProjector

/-! Temporary C workspace. The header, label and flag arrays are backed
up once per score. The per-frame type vector, two indicator arrays and
one chunk of histogram records are reused at every coordinate ordinal.
All of them lie below the emitter's private workspace. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Collision CellRam
variable {p k a s w K reserve : ℕ} [hp : Fact p.Prime] {J : Job p k}

abbrev originals (J : Job p k) := J.tmp+64+3*J.n
abbrev span (J : Job p k) := J.M - header k
abbrev types (J : Job p k) := J.originals + 4*J.total
abbrev weights (J : Job p k) := J.types + J.total
abbrev recordsBase (J : Job p k) := J.weights + J.total
abbrev targets (J : Job p k) := (primaries J.x.C).length
abbrev cells (J : Job p k) (a : ℕ) := J.targets*p^a
abbrev work (J : Job p k) (a : ℕ) := J.recordsBase + J.cells a * stride p k
abbrev coordinates (J : Job p k) := J.dim^(k+k)

def scratchEnd (J : Job p k) := J.tmp+64+3*J.n+6*J.total + J.n*p^J.h * stride p k

structure Capacity (J : Job p k) (s w K reserve : ℕ) : Prop where
  reg : J.Regions s w
  placed : J.scratchEnd + reserve ≤ s
  matrix : K + J.x.c*p^J.h ≤ reserve
  height : p^J.h ≤ w
  steps : J.coordinates ≤ w
  strideWord : stride p k ≤ w
  pair : J.n^2+1 ≤ w
  products : (J.n^2+1)^k ≤ w
  budget : J.coordinates * (J.n*p^J.h*CellRam.budget p k (J.n^2+1)) ≤ w

theorem base_eq (J : Job p k) : J.recordsBase = J.tmp+64+3*J.n+6*J.total := by
  unfold recordsBase weights types originals
  omega

theorem cells_le (valid : J.Valid) (ha : a ≤ J.h) : J.cells a ≤ J.n*p^J.h :=
  Nat.mul_le_mul ((primaries_length _).trans valid.admissible.lengthC)
    (Nat.pow_le_pow_right hp.out.pos ha)

theorem work_le (valid : J.Valid) (ha : a ≤ J.h) : J.work a ≤ J.scratchEnd := by
  unfold work scratchEnd
  rw [base_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (cells_le valid ha)) _

theorem bounds (J : Job p k) (a : ℕ) :
    J.tmp+64+3*J.n = J.originals ∧ J.originals+4*J.total = J.types ∧
    J.types+J.total = J.weights ∧ J.weights+J.total = J.recordsBase ∧
    J.recordsBase + J.targets*p^a*stride p k = J.work a :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem span_eq (J : Job p k) :
    header k+J.span = J.M ∧ J.tmp + J.span = J.types := by
  have h : J.M = (128+k)+3*J.n+4*J.total := rfl
  unfold span types originals header
  omega

theorem Capacity.size (cap : J.Capacity s w K reserve) (valid : J.Valid) (ha : a ≤ J.h) :
    J.work a + reserve ≤ s := (Nat.add_le_add_right (work_le valid ha) _).trans cap.placed

theorem Capacity.pow (cap : J.Capacity s w K reserve) : p^(k+k) ≤ w := by
  have hp₀ : 0 < choices p k := Nat.pow_pos hp.out.pos
  exact (Nat.le_mul_of_pos_right _ hp₀).trans ((Nat.le_add_left _ 1).trans cap.strideWord)

theorem Capacity.room (cap : J.Capacity s w K reserve) (valid : J.Valid) (ha : a ≤ J.h) :
    CellRam.Room p k J.recordsBase (J.cells a) (J.n^2+1) s w := by
  have ord := cap.reg.order
  have bound := (Nat.le_add_right _ _).trans (cap.size valid ha)
  have one : 1 ≤ J.coordinates := Nat.pow_pos cap.reg.dim
  exact ⟨by rw [base_eq];omega,bound,cap.reg.short,cap.strideWord,by omega,cap.pair,
    cap.products,(Nat.mul_le_mul_right _ (cells_le valid ha)).trans
      ((Nat.le_mul_of_pos_left _ one).trans cap.budget)⟩

theorem Capacity.key_limit (cap : J.Capacity s w K reserve) : J.n < w := by
  have := cap.reg.order
  have := cap.reg.idEnd
  omega

theorem Capacity.digit_limit (cap : J.Capacity s w K reserve) : J.dim ≤ w := by
  have := cap.reg.order
  have := cap.reg.dimension
  have := cap.reg.digitsAddr
  omega

end Word3.Rank.Deploy.Job
