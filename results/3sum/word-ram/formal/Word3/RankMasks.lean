import Word3.RankMask

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition Packed CellRam Collision
variable {p k s w a b c K f reserve j time r : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m u v source origin I : Store}
variable {z : Frame J.dim (k+k)} {P : Plan p J.dim a (b+c)} {engine : Code}

structure Protected (J : Job p k) (a : ℕ) (m u : Store) : Prop where
  saved : J.stored m u
  types : ∀ i, J.types ≤ i → i < J.weights → u i = m i
  cells : ∀ i, J.recordsBase ≤ i → i < J.work a → u i = m i

theorem Protected.trans (h : J.Protected a m u) (h' : J.Protected a u v) :
    J.Protected a m v :=
  ⟨h.saved.trans h'.saved,
    fun _ hi hu => (h'.types _ hi hu).trans (h.types _ hi hu),
    fun _ hi hu => (h'.cells _ hi hu).trans (h.cells _ hi hu)⟩

theorem Protected.typed (h : J.Protected a m u) (old : J.typed z m) : J.typed z u := by
  have hw : J.types+J.total = J.weights := rfl
  exact fun i => (h.types _ (by omega) (by omega)).trans (old i)

theorem protected_mask (reg : J.Regions s w) (a : ℕ) {base n : ℕ}
    (h : outside m u base n) (hl : J.weights ≤ base) (he : base+n ≤ J.recordsBase) :
    J.Protected a m u := by
  have ord := reg.order
  have hh := J.span_eq
  have hw : J.types+J.total = J.weights := rfl
  have keep : unchangedExcept m u J.weights J.recordsBase :=
    fun i hi hu => h _ (by omega) (by omega)
  exact ⟨keep.stable reg (by omega),
    fun _ hi hu => h.middle (by omega) (by omega),fun _ hi hu => h.middle (by omega) (by omega)⟩

def mask (k : ℕ) (t : PairType p k) : Code :=
  .seq (sideMask k false (pack t.1)) (sideMask k true (pack t.2))

def maskPrice (J : Job p k) := (J.x.a+J.x.b)*109+181

theorem mask_run (I : Store) (r : ℕ) (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (trial : J.Trial source origin f b c P m) (ptr : J.Pointers a K m)
    (types : J.typed z m) (t : PairType p k) :
    ∃ out, Run I r s w (mask k t) m out J.maskPrice ∧ J.Protected a m out ∧
      J.Panel b c P f J.weights (J.work a) (Data.indicator J.D.x z t.1)
        (Data.indicator J.D.y z t.2) out := by
  have reg := cap.reg
  have ord := reg.order
  have hh := J.span_eq
  have hA := cap.all valid ha
  have hw : J.types+J.total = J.weights := rfl
  have hc : J.weights+J.total = J.recordsBase := rfl
  have n : J.total = J.x.a+J.x.b+J.x.c := rfl
  obtain ⟨u,ru,left,fu⟩ := sideMask_run (offset := 0) I r valid cap ha trial.fixed ptr
    types false J.D.x J.x.A t.1 (by omega) ⟨rfl,rfl⟩ J.read_left
  have hu := protected_mask reg a fu (by omega) (by omega)
  have state := trial.move valid reg (hu.saved.shield reg)
  obtain ⟨out,ro,right,fo⟩ := sideMask_run (offset := J.x.a) I r valid cap ha
    state.fixed (hu.saved.ptr reg ptr) (hu.typed types)
    true J.D.y J.x.B t.2 (by omega) ⟨rfl,rfl⟩ J.read_right
  have stable := hu.trans (protected_mask reg a fo (by omega) (by omega))
  have labels := trial.move valid reg (stable.saved.shield reg)
  have ctrl := stable.saved.ptr reg ptr
  refine ⟨_,run_lift (.seq ru ro) (by unfold maskPrice;omega),stable,
    labels.fixed,labels.offsets,labels.labels,labels.counts,labels.phase,ctrl.weights,ctrl.work,
    by omega,by omega,labels.clear,?_,right,?_,?_⟩
  · intro i
    have hi := left i
    rw [Nat.add_zero] at hi
    exact (fo.middle (by omega) (by omega)).trans hi
  all_goals intro x;unfold Data.indicator;split <;> simp

def emitType (k : ℕ) (engine : Code) (t : PairType p k) := Code.seq (mask k t) engine

theorem emit_run (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (trial : J.Trial source origin f b c P m) (ptr : J.Pointers a K m)
    (types : J.typed z m) (t : PairType p k) (h6 : origin 6 = j)
    (emit : J.Emit source I r s w K engine time f j b c P)
    (safe : Word3.Ram.Fits w m) :
    ∃ out cost, Run I r s w (emitType k engine t) m out cost ∧
      cost ≤ J.maskPrice + time + 1 ∧ J.Protected a m out ∧
      ∀ i ∈ primaries J.x.C, ∀ e : Dig p a,
        out (J.work a+K+i.val*p^J.h+(Numbering.labels p a e).val) =
          ↑((CellRam.row J.D P z (J.x.C i) e).counts t) := by
  have reg := cap.reg
  have hh := J.span_eq
  have hA := cap.all valid ha
  obtain ⟨u,ru,kept,ready⟩ := mask_run I r valid cap ha trial ptr types t
  have state := trial.move valid reg (kept.saved.shield reg)
  obtain ⟨out,cost,ro,ct,read,hactive,stable⟩ :=
    emit _ _ _ state.prior (state.index.trans h6) ready (ru.safe safe)
  have fixed : J.rigid a u out := ⟨hactive,stable⟩
  refine ⟨_,_,.seq ru ro,by omega,kept.trans ⟨fixed.stored,?_,?_⟩,?_⟩
  · exact fun _ hi hu => stable _ (by omega) (by omega)
  · exact fun _ hi hu => stable _ (by omega) hu
  exact fun i hi e => (read i hi e).trans
    (J.D.pairHistogram_indicator P (J.x.C i) e z t).symm

end Word3.Rank.Deploy.Job
