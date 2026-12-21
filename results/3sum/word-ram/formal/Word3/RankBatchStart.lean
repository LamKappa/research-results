import Word3.RankBatchControl

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam CellRam
variable {p k a b c f s w K reserve : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : Plan p J.dim a (b+c)}
variable {m u source origin : Store}

def initializeBatch (p k K : ℕ) : Code :=
  .seq (block (layout p k K)) <|
    .seq (initialPowers p k) (block (controlFields k))

def startup (J : Job p k) := (J.h+(k+k))*37+610

theorem initialize_run (I : Store) (r : ℕ) (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (state : J.Trial source origin f b c P m) :
    ∃ out, Run I r s w (initializeBatch p k K) m out J.startup ∧
      J.Trial source origin f b c P out ∧ J.Pointers a K out ∧ J.Tick 0 J.coordinates 0 out := by
  have ord := cap.reg.order
  obtain ⟨u,ru,ptr,fu⟩ := layout_run I r valid cap ha state.fixed state.counts.hsize
  obtain ⟨v,rv,power,total,fv⟩ := initialPowers_run I r valid cap
    ((fu _ (by omega)).trans state.fixed.inputs.1.high)
    ((fu _ (by decide)).trans state.fixed.directory.dimension)
  have tmp : J.Temporary a K v := by
    obtain ⟨types,wg,cell,count,work,site⟩ := ptr
    constructor <;> apply Eq.trans (fv _ (by decide) (by decide)) <;> assumption
  obtain ⟨out,rr,hctrl,ht,fo⟩ := controlFields_run I r valid cap ha tmp power total
  have same : J.shield m v := fun i hi =>
    (fv i (by omega) (by omega)).trans (fu i (by omega))
  refine ⟨_,run_lift (.seq ru (.seq rv rr)) (by unfold startup;omega),
    state.move valid cap.reg (same.trans fo),hctrl,ht⟩

def rigid (J : Job p k) (a : ℕ) (m u : Store) :=
  J.intact m u ∧ ∀ i, J.tmp ≤ i → i < J.work a → u i = m i

theorem rigid.stored (h : J.rigid a m u) : J.stored m u := by
  have hl : J.types ≤ J.work a := by unfold work recordsBase weights;omega
  exact ⟨h.1,fun i hi hu => h.2 i hi (by omega)⟩

end Word3.Rank.Deploy.Job
