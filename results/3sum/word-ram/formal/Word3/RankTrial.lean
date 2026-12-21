import Word3.RankBatchRestore

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition Packed
variable {p k a b c f n j dest s w K reserve : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m u source origin : Store} {P : Plan p J.dim a (b+c)}

structure Trial (J : Job p k) (source origin : Store) (f b c : ℕ)
    (P : Plan p J.dim a (b+c)) (m : Store) : Prop where
  fixed : J.Cache m
  offsets : J.Offsets m
  labels : J.Labels b c P m
  counts : J.Counters a b c m
  phase : m (header k+12) = f
  index : m 6 = origin 6
  clear : ∀ i < J.total, m (J.flags+i) = 0
  prior : J.unchanged source m
  backup : J.Snap origin m

def prepare (k : ℕ) : Code := .seq (mirrorCode k false) (clearFlags k)

def prepareTime (J : Job p k) := J.mirrorTime + J.total*54 + 74

theorem prepare_run (I : Store) (r : ℕ) (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (prior : J.unchanged source m) (state : J.State b c P m)
    (mode : m (header k+12) = f) (safe : Word3.Ram.Fits w m) :
    ∃ out t, Run I r s w (prepare k) m out t ∧ t ≤ J.prepareTime ∧
      J.Trial source m f b c P out := by
  have reg := cap.reg
  have ord := reg.order
  have hs := J.span_eq
  have hf : J.flags + J.total = J.M := by unfold flags;have := reg.full;omega
  have ho : J.O ≤ J.flags := Nat.le_add_right _ _
  obtain ⟨u,t,ru,cu,snap,keep⟩ := snapshot I r cap safe state.fixed
  have st := keep.2.state valid reg state
  obtain ⟨out,rr,empty,fo⟩ := clearFlags_run I r reg st.fixed
  have eq (i) (hi : 22 ≤ i) (he : i < J.flags ∨ J.M ≤ i) :=
    fo.middle hi (show i < J.flags ∨ J.flags+J.total ≤ i by omega)
  have fixed : J.preserve u out := fun i hi =>
    eq _ (by unfold retainedSlot inputSlot at hi;omega) (by unfold retainedSlot inputSlot at hi;omega)
  have flag : Partition.preserve u out := fo.keep (by omega)
  have input := (prior.trans (keep.2.control reg).1).trans fixed.inputs
  have phase : out (header k+12) = f :=
    (eq _ (by omega) (by omega)).trans (((keep.2.control reg).2 _ (Or.inl rfl)).trans mode)
  have labels : J.Labels b c P out := by
    refine ⟨?_,?_,?_⟩
    · exact fun i => (eq _ (by omega) (by unfold flags;omega)).trans (st.labels.high i)
    · exact fun i => (eq _ (by omega) (by unfold flags;omega)).trans (st.labels.middle i)
    exact fun i => (eq _ (by omega) (by unfold flags;omega)).trans (st.labels.tail i)
  refine ⟨_,_,.seq ru rr,by unfold prepareTime;omega,st.fixed.move valid reg fixed,
    offsets_move reg valid st.offsets ?_,labels,st.counts.move ?_,phase,
    (keep.1.trans flag) _ (by decide) (by decide),empty,input,?_,snap.control.1.trans flag,?_⟩
  · exact fun _ hi _ => eq _ (by omega) (by omega)
  · exact fun _ hi hu => eq _ (by omega) (by omega)
  · exact fun _ hi => (eq _ (by omega) (by omega)).trans (snap.copy _ hi)
  exact fun i hi he => (eq _ (by unfold static at hi;omega) (by omega)).trans
    (snap.control.2 i hi he)

theorem Stamped.next {a' b' c' : ℕ} {Q : Plan p J.dim a' (b'+c')}
    {old : Fin J.total → ℕ} (h : J.Stamped f n j dest old m u)
    (valid : J.Valid) (reg : J.Regions s w) (hf : f < 3)
    (hd : J.O ≤ dest) (he : dest+J.total ≤ J.flags)
    (base : J.Trial source origin f b c P m)
    (labels : J.Labels b' c' Q u) (counts : J.Counters a' b' c' u) :
    J.Trial source origin f b' c' Q u := by
  have ord := reg.order
  have hs := J.span_eq
  have ht : J.flags + J.total = J.M := by unfold flags;have := reg.full;omega
  have fixed : J.preserve m u := by
    intro i hi
    unfold retainedSlot inputSlot at hi
    exact h.frame _ (by omega) (by omega) (by omega) (by omega)
  have scan : Partition.preserve m u :=
    fun _ hi hj => h.frame _ (Or.inl ⟨hi,hj⟩) (by omega) (by omega) (by omega)
  refine ⟨base.fixed.move valid reg fixed,offsets_move reg valid base.offsets ?_,
    labels,counts,?_,(scan _ (by decide) (by decide)).trans base.index,?_,
    base.prior.trans fixed.inputs,?_,base.backup.control.1.trans scan,?_⟩
  · exact fun _ hi _ => h.frame _ (by omega) (by omega) (by omega) (by omega)
  · exact (h.frame _ (by omega) (by omega) (by omega) (by omega)).trans base.phase
  · exact fun _ hi => (h.frame _ (by omega) (by omega) (by omega) (by omega)).trans
      (base.clear _ hi)
  · exact fun _ hi => (h.frame _ (by omega) (by omega) (by omega) (by omega)).trans
      (base.backup.copy _ hi)
  intro i hi hh
  exact (h.frame _ (by unfold static at hi;omega) (by omega) (by omega) (by omega)).trans
    (base.backup.control.2 i hi hh)

end Word3.Rank.Deploy.Job
