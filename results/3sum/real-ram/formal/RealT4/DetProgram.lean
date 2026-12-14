import RealT4.DetStep

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Ordered RealT4.Det
variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid}
  {ts : I → List Det.Job}

def Eval.promote {y : I → Random.Job} {s : I → ℝ} (f : Eval C y) (z : Eval C s) :
    Eval C (fun i => Det.promote (y i)) :=
  f.left.both (f.right.left.both
    ((f.right.right.left.actual z).both (f.right.right.right.actual z)))

def Eval.project {y : I → Det.Job} (f : Eval C y) :
    Eval C (fun i => Det.project (y i)) :=
  f.left.both (f.right.left.both (f.right.right.left.left.both f.right.right.right.left))

theorem mark_bound {e : Mark} {d M : ℕ} (h : fine d e.1) (hd : d ≤ M) :
    InputOK M e := ⟨⟨h.1.le.trans hd,h.2.le.trans hd⟩,⟨trivial,trivial⟩,trivial⟩

theorem record_bound {q z : Det.Job} {g : Grid} {a : Axis} {M : ℕ}
    (h : InputOK M q) (p : progress g a q z) (hd : side g ≤ M) : InputOK M z := by
  change InputOK M z.1 ∧ InputOK M z.2.1 ∧ InputOK M z.2.2.1 ∧ InputOK M z.2.2.2
  rw [p.1,p.2.1]
  exact ⟨h.1,h.2.1,mark_bound p.2.2.1.left.1 hd,mark_bound p.2.2.1.right.1 hd⟩

def Dual.stages (v : Dual C g) (l : I → List Det.Job) (i : I) (j : ℕ) :=
  (l i).map (fun q => evolve (C.level i) (g i) (v.delta.ref i) (v.catalog.ref i) q j)

def Dual.solve (v : Dual C g) (cap : ∀ i, area (g i) < 2^C.level i)
    (f : Batch C ts) (ok : ∀ i, ∀ t ∈ ts i, OK (g i) (v.delta.ref i) t.2) :
    Batch C (fun i => v.stages ts i (phases (C.level i))) := by
  let n := fun i => phases (C.level i)
  let d : Eval C n := C.h.mul (C.const factor)
  let fee : Tiny C n := (Tiny.level C).times (Budget.const _ factor)
  let z := C.w+1+f.eval.k + (C.w+1+v.d.k)
  have safe : ∀ i, ∀ j < n i, InputOK (words (C.level i) z) (v.stages ts i j) := by
    intro i j _
    apply (ok_list _).mpr
    intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    have hv := (ok_list _).mp (f.eval.safe i) _ hq
    have he := evolves (ok _ q hq) (v.catalog.book _) (cap i) j
    exact record_bound (input_mono hv (words_mono _ (Nat.le_add_right _ _))) he
      ((v.d.short i).trans (words_mono _ (Nat.le_add_left _ _)))
  let s : StateOK C n (v.stages ts) := ⟨z,safe⟩
  let D := d.rounds s C.vol
  let p := fun j : Turns n => j.val.1
  let data := v.pull D p (fun _ => rfl) (fun _ => rfl) D.unit.use.left
  let cur : Batch D (fun j => v.stages ts (p j) j.val.2) :=
    ⟨D.use.right.right,⟨f.cost.k,fun j => (List.length_map _).le.trans (f.cost.le _)⟩⟩
  have good : ∀ j : Turns n, ∀ q ∈ v.stages ts (p j) j.val.2,
      OK (g (p j)) (v.delta.ref (p j)) q.2 := by
    intro j q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact (evolves (ok _ _ ha) (v.catalog.book _) (cap _) _).2.2.1
  let next := data.advance (fun j => cap (p j)) cur good
  refine ⟨d.repeatAll _ s ?_ fee (next.eval.change ?_),
    f.cost.down (fun _ => (List.length_map _).le)⟩
  · exact f.eval.change (fun i => by change _=(ts i).map id;simp)
  · intro j; unfold stages;rw [List.map_map];rfl

def Dual.reports {cs : I → Block} (v : Dual C g) (cap : ∀ i, area (g i) < 2^C.level i)
    (f : Eval C cs) (p : ∀ i, OrderedGrid (g i))
    (b : Budget C (fun i => (cs i).length*(2*blocks (g i)+1))) :
    Batch C (fun i => Det.reports (C.level i) (g i) (v.delta.ref i)
      (v.catalog.ref i) (cs i)) := by
  let jobs := v.toDevice.jobs f p b
  let view := v.toView.localAt jobs
  let promoted := jobs.map (fun _ => Det.promote) (jobs.eval.items.use.right.promote view.δ)
  have ok : ∀ i, ∀ q ∈ (Random.jobs (g i) (cs i)).map Det.promote,
      OK (g i) (v.delta.ref i) q.2 := by
    intro i q hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    exact promote_good (v.delta.book i) (Random.jobs_legal (p i) _ t ht)
  let after := v.solve cap promoted ok
  let output := after.map (fun i t => Random.report (g i) (Det.project t))
    ((v.toView.localAt after).report after.eval.items.use.right.project)
  exact output.change (fun i => by
    unfold stages Random.jobs Det.reports
    rw [List.map_map,List.map_map,List.map_map]
    rfl)

end RealT4.Circuit
