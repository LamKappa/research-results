import Word3.RankBatchPower

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition CellRam
variable {p k a b c f s w K : ℕ} [hp : Fact p.Prime] {J : Job p k}
variable {P : Plan p J.dim a (b+c)} {m u v source origin : Store}

def shield (J : Job p k) (m u : Store) : Prop :=
  ∀ i, (5 ≤ i ∧ i < 14) ∨ (22 ≤ i ∧ i < 34) ∨ i=45 ∨ i=49 ∨
      (header k ≤ i ∧ i < header k+33) ∨ (reps k ≤ i ∧ i < J.types) → u i = m i

theorem shield.trans (h : J.shield m u) (h' : J.shield u v) :
    J.shield m v := fun _ hi => (h' _ hi).trans (h _ hi)

theorem Trial.move (h : J.Trial source origin f b c P m)
    (valid : J.Valid) (reg : J.Regions s w) (he : J.shield m u) :
    J.Trial source origin f b c P u := by
  have ord := reg.order
  have hh := J.span_eq
  have hf : J.flags+J.total = J.M := by unfold flags;have := reg.full;omega
  have hl : J.O ≤ J.flags := Nat.le_add_right _ _
  have hfix : J.preserve m u := fun _ hi =>
    he _ (by unfold retainedSlot inputSlot at hi;omega)
  have ctrl : Partition.preserve m u := fun _ hi hu => he _ (Or.inl ⟨hi,hu⟩)
  refine ⟨h.fixed.move valid reg hfix,offsets_move reg valid h.offsets ?_,
    h.labels.move ?_,h.counts.move ?_,(he _ (by omega)).trans h.phase,
    (ctrl _ (by decide) (by decide)).trans h.index,?_,
    h.prior.trans hfix.inputs,?_,h.backup.control.1.trans ctrl,?_⟩
  · exact fun _ hi hu => he _ (by omega)
  · exact fun _ hi hu => he _ (by omega)
  · exact fun _ hi hu => he _ (by omega)
  · exact fun i hi => (he _ (by omega)).trans (h.clear _ hi)
  · exact fun i hi => (he _ (by omega)).trans (h.backup.copy _ hi)
  exact fun i hi hu => (he _ (by unfold static at hi;omega)).trans
    (h.backup.control.2 i hi hu)

structure Pointers (J : Job p k) (a K : ℕ) (m : Store) : Prop where
  weights : m (header k+33) = J.weights
  work : m (header k+34) = J.work a
  cell : m (header k+35) = J.recordsBase
  types : m (header k+36) = J.types
  stride : m (header k+37) = ↑(p^J.h)
  count : m (header k+41) = J.cells a
  site : m (header k+42) = ↑(J.work a+K)

structure Tick (J : Job p k) (i left acc : ℕ) (m : Store) : Prop where
  frame : m (header k+38) = i
  leftRead : m (header k+39) = left
  score : m (header k+40) = acc

def stored (J : Job p k) (m u : Store) :=
  J.intact m u ∧ ∀ j, J.tmp ≤ j → j < J.types → u j = m j

theorem stored.trans (h : J.stored m u) (g : J.stored u v) :
    J.stored m v := ⟨h.1.trans g.1,fun _ hi hu => (g.2 _ hi hu).trans (h.2 _ hi hu)⟩

theorem stored.shield (h : J.stored m u) (reg : J.Regions s w) : J.shield m u := by
  have := reg.order
  intro i hi
  by_cases ht : J.tmp ≤ i
  · exact h.2 _ ht (by omega)
  by_cases hl : i < 14
  · exact h.1.1 _ (by omega) hl
  exact h.1.2 _ (by unfold static;omega)

theorem Pointers.move (h : J.Pointers a K m)
    (he : ∀ i, header k+33 ≤ i → i < header k+43 →
      i < header k+38 ∨ header k+40 < i → u i = m i) : J.Pointers a K u := by
  obtain ⟨w,b,c,t,s,n,v⟩ := h
  constructor <;> apply Eq.trans (he _ (by omega) (by omega) (by omega)) <;> assumption

theorem stored.controls (h : J.stored m u) (reg : J.Regions s w) :
    ∀ i, header k ≤ i → i < header k+43 → u i = m i := by
  have := reg.order
  exact fun i hi hu => h.1.2 _ (by unfold static;omega)

theorem stored.ptr (h : J.stored m u) (reg : J.Regions s w) (ptr : J.Pointers a K m) :
    J.Pointers a K u :=
  ptr.move fun _ hi hu _ => h.controls reg _ (by omega) hu

theorem stored.tick {i j acc : ℕ} (h : J.stored m u) (reg : J.Regions s w)
    (time : J.Tick i j acc m) : J.Tick i j acc u := by
  obtain ⟨a,b,c⟩ := time
  constructor <;> apply Eq.trans (h.controls reg _ (by omega) (by omega)) <;> assumption

end Word3.Rank.Deploy.Job
