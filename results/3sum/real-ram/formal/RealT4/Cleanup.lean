import RealT4.RandomBatch

noncomputable section
namespace RealT4.Circuit
open RealT4.Board RealT4.Machine RealT4.Random RealT4.Probability

variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid} {ts : I → List Job}

def Index.tailCount (v : Index C g) (f : Batch C ts) (ok : ∀ i, ∀ t ∈ ts i, legal (g i) t) :
    Eval C (fun i => cleanup (g i) (ts i)) := by
  let sizes := v.mass f (fun _ t => t.2) f.eval.items.use.right.right ok
  let live := sizes.map (fun _ m => decide (0<m))
    ((sizes.eval.items.const 0).lt sizes.eval.items.use.right)
  let pending := live.eval.any live.cost
  let run := pending.branch (v.d.mul v.d) (C.const 0)
  exact run.change (fun i => by simp only [List.map_map,List.any_map]; rfl)

def Index.price (v : Index C g) {r : I → ℕ} (w : Short C r)
    (a : Budget (C.rebill r) (fun i => blocks (g i)*side (g i)*side (g i))) :
    Index (C.rebill r) g := by
  let D := C.rebill r
  let base := v.toView.pull D id (fun _ => rfl) D.unit.use
  let d : Device D g := ⟨base,v.pos,v.mp,v.dp,⟨w.k,w.le⟩,a⟩
  exact ⟨d,v.delta.pull D id (fun _ => rfl) D.unit.use⟩

def Index.finishStage (v : Index C g) (cap : ∀ i, area (g i)<2^C.level i)
    (f : Batch C ts) (ok : ∀ i, ∀ t ∈ ts i, legal (g i) t)
    (r : I → ℕ) (w : Short C r)
    (a : Budget (C.rebill r) (fun i => blocks (g i)*side (g i)*side (g i)))
    (b : Budget (C.rebill r) (fun i => (ts i).length))
    (charges : Budget C (fun i => cleanup (g i) (ts i)*(r i+1))) :
    Batch C (fun i => finishAll (C.level i) (g i) (ts i) (cleanup (g i) (ts i))) := by
  let aux := v.price w a
  let n := fun i => cleanup (g i) (ts i)
  let d := v.tailCount f ok
  let states := fun i => finishAll (C.level i) (g i) (ts i)
  let s : StateOK C n states :=
    ⟨stageWidth v.toView f,fun i j _ => batch_width v.toView f i _
      (fun t ht => finish_refines (cap i) (ok i t ht) j)⟩
  let D := d.rounds s r
  let p := fun j : Turns n => j.val.1
  let data := aux.pull D p (fun _ => rfl) (fun _ => rfl) D.unit.use.left
  let cur : Batch D (fun j => states (p j) j.val.2) :=
    ⟨D.use.right.right,⟨b.k,fun j => (List.length_map _).le.trans (b.le (p j))⟩⟩
  let update := data.round (fun j => cap (p j)) cur (D.unit.const 0)
    (fun j => clean_jobs (cap _) (ok _) _)
  refine ⟨d.iter states s ?_ r charges (update.eval.change ?_),
    f.cost.down (fun _ => (List.length_map _).le)⟩
  · exact f.eval.change (fun i => by change _=(ts i).map id;simp)
  · intro j
    unfold Random.round states finishAll
    rw [List.map_map]; rfl

/-- Repeated rounds and the data-dependent deterministic tail. The smaller budget
r is the cost per round, C.vol is allowed to depend on the actual tape. -/
def Index.solve {s : I → Tape} (v : Index C g) (cap : ∀ i, area (g i)<2^C.level i)
    (f : Batch C ts) (ok : ∀ i, ∀ t ∈ ts i, legal (g i) t)
    (seed : Eval C s) (hs : ∀ i, s i ∈ tapes (C.level i) (rounds (C.level i)))
    (r : I → ℕ) (w : Short C r)
    (a : Budget (C.rebill r) (fun i => blocks (g i)*side (g i)*side (g i)))
    (b : Budget (C.rebill r) (fun i => (ts i).length))
    (charges : Budget C (fun i => tailLength (C.level i) (g i) (ts i) (s i)*(r i+1))) :
    Batch C (fun i => complete (C.level i) (g i) (ts i) (s i)) := by
  let initial := v.before cap f ok seed hs
  exact v.finishStage cap initial (fun i => walk_jobs (cap i) (ok i) _) r w a
    (b.down (fun _ => (List.length_map _).le)) charges

end RealT4.Circuit
