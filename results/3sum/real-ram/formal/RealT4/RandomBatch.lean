import RealT4.LongFold

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Random RealT4.Probability

variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid} {ts : I → List Job}

def Eval.pushBit {a : I → Bool} {n : I → ℕ} (x : Eval C a) (y : Eval C n) :
    Eval C (fun i => Probability.pushBit (a i) (n i)) :=
  x.branch ((y.add y).add (C.const 1)) (y.add y)

def Eval.number {l : I → List Bool} (f : Eval C l)
    (h : ∀ i, (l i).length ≤ C.level i)
    (b : Budget C (fun i => (l i).length)) :
    Eval C (fun i => Probability.number (l i)) := by
  let v := fun (_ : I) => Probability.number
  let s : AccOK C l v := ⟨1,fun i t he => (number_lt t).le.trans
    (Nat.pow_le_pow_right (by decide) (by
      have := he.length_le.trans (h i)
      omega))⟩
  let d := f.scans s
  exact f.fold v s (C.const 0) b (d.use.right.left.pushBit d.use.right.right)

def coinCount (C : Context I X) : Tiny C (fun i => Random.rounds (C.level i)) :=
  ((Tiny.level C).times (Budget.const _ 64)).down (fun i => (mul_comm 64 (C.level i)).le)

def Eval.wordsFromTape {s : I → Tape} (p : Eval C s) (hs : ∀ i, s i ∈ tapes (C.level i)
    (Random.rounds (C.level i))) :
    Eval C (fun i => (s i).map Probability.number) := by
  let b := (coinCount C).budget
  have len := fun i => (tapes_mem.mp (hs i)).1
  let c := (b.times ((Tiny.level C).add (Budget.const _ 1))).down
    (b:=fun i => (s i).length*(C.level i+1)) (by intro i;rw [len])
  apply p.mapWork C.level c (fun _ => Probability.number)
  let D := p.iterCtx C.level
  have hl (j : Items s) : j.val.2.length ≤ D.level j :=
    ((tapes_mem.mp (hs j.val.1)).2 j.val.2 j.property).le
  exact D.use.right.number hl ((Budget.base D).down hl)

theorem job_width {g : Grid} {t u : Job} {M : ℕ} (e : Random.refines g t u)
    (ht : InputOK M t) (hs : side g ≤ M) :
    InputOK M u := by
  have ha := e.2.2.1.2.1
  have hb := e.2.2.1.2.2
  change InputOK M u.1 ∧ InputOK M u.2.1 ∧ InputOK M u.2.2.1 ∧ InputOK M u.2.2.2
  rw [e.1,e.2.1]
  exact ⟨ht.1,ht.2.1,⟨ha.1.le.trans hs,ha.2.le.trans hs⟩,⟨hb.1.le.trans hs,hb.2.le.trans hs⟩⟩

def stageWidth (v : View C g) (f : Batch C ts) := C.w+1+f.eval.k+(C.w+1+v.d.k)

theorem batch_width (v : View C g) (f : Batch C ts) (i : I) (next : Job → Job)
    (ok : ∀ t ∈ ts i, Random.refines (g i) t (next t)) :
    InputOK (words (C.level i) (stageWidth v f)) ((ts i).map next) := by
  apply (ok_list _).mpr
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have ht := (ok_list _).mp (f.eval.safe i) a ha
  exact job_width (ok _ ha) (input_mono ht (words_mono _ (Nat.le_add_right _ _)))
    ((v.d.short i).trans (words_mono _ (Nat.le_add_left _ _)))

def Index.walk {zs : I → List ℕ} (v : Index C g)
    (cap : ∀ i, area (g i) < 2^C.level i)
    (f : Batch C ts) (ok : ∀ i, ∀ t ∈ ts i, legal (g i) t)
    (seed : Eval C zs) (hs : Tiny C (fun i => (zs i).length)) :
    Batch C (fun i => (ts i).map (Random.walk (C.level i) (g i) (zs i))) := by
  let v₀ := fun i l => (ts i).map (Random.walk (C.level i) (g i) l)
  let bd : AccOK C zs v₀ := ⟨stageWidth v.toView f,fun i l _ =>
    batch_width v.toView f i _ (fun t ht => walk_refines (cap i) (ok i t ht) l)⟩
  let D := seed.longScans bd
  let r := fun j : Scans zs => j.val.1
  let view := v.pull D r (fun _ => rfl) (fun _ => rfl) D.unit.use.left
  let xs := fun j : Scans zs => v₀ (r j) j.val.2.2
  let cur : Batch D xs := ⟨D.use.right.right,⟨f.cost.k,fun j =>
      (List.length_map _).le.trans (f.cost.le (r j))⟩⟩
  let e := view.round (fun j => cap (r j)) cur D.unit.use.right.left
    (fun j => walk_jobs (cap _) (ok _) _)
  refine ⟨seed.foldAll v₀ bd ?_ hs (e.eval.change ?_), f.cost.down (fun _ => (List.length_map _).le)⟩
  · exact f.eval.change (fun i => by change _=(ts i).map id; simp)
  · intro j;unfold Random.round xs v₀; rw [List.map_map];rfl

def Index.before {s : I → Tape} (v : Index C g)
    (cap : ∀ i, area (g i) < 2^C.level i)
    (f : Batch C ts) (ok : ∀ i, ∀ t ∈ ts i, legal (g i) t)
    (seed : Eval C s) (hs : ∀ i, s i ∈ tapes (C.level i) (Random.rounds (C.level i))) :
    Batch C (fun i => beforeCleanup (C.level i) (g i) (ts i) (s i)) :=
  v.walk cap f ok (seed.wordsFromTape hs) ((coinCount C).down
    (fun i => by rw [List.length_map,(tapes_mem.mp (hs i)).1]))

end RealT4.Circuit
