import Word3.ColumnAddress

/-! Semantic conversion between the sparse-debit state and the
    corrected dense computation for this very monomial. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000
namespace Word3.Columns
open Word3.Ram Probe Probe.Axes Routes

variable {κ p m a v d b off : ℕ} [Fact p.Prime] (kit : Kit κ p m a)

theorem unpacked_corrected (x : Instance) (q : Carry.Pattern d) (u : Job (d+1)) :
    unpacked (m:=m) (a:=a*v) (columnFor kit x v b off q) u =
      corrected kit.block (a*v) (retained kit.block (a*v) x b off q)
        (Seed.emit kit x v b off q) (left x b off u) (right x b off u) := by
  funext k
  simp only [unpacked,columnFor,AddEquiv.apply_symm_apply]

namespace Batch
variable {kit} {X : Type} {C : Context X} {g : ℕ} (A : Batch C kit g)

def retainedFor (j : Ord C κ p) :=
  retained kit.block (copies m a j) (A.inst j.1.1)
    (Scale.base κ) (C.n j.1.1^κ) (A.q j.1.1)

theorem table_eq (j : Ord C κ p) :
    A.table j =
      corrected kit.block (copies m a j) (A.retainedFor j)
       (Seed.emit kit (A.inst j.1.1) (Scale.outer m a (C.n j.1.1))
         (Scale.base κ) (C.n j.1.1^κ) (A.q j.1.1)) (A.fa j) (A.fb j) :=
  unpacked_corrected (v:=Scale.outer m a (C.n j.1.1)) (b:=Scale.base κ) (off:=C.n j.1.1^κ)
    kit (A.inst j.1.1) (A.q j.1.1) (job j)

theorem table_result (j : Ord C κ p) :
    A.table j =
      Seed.result (v:=Scale.outer m a (C.n j.1.1)) kit (A.retainedFor j) (A.fa j) (A.fb j)
        (Nat.le_of_lt_succ (selected p m (copies m a j) (tailRows p m (copies m a j))).isLt) :=
  A.table_eq j

end Batch
end Word3.Columns
