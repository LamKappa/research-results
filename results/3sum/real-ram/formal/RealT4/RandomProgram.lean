import RealT4.StairCompiler

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Ordered RealT4.Board RealT4.Random RealT4.Probability

variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid}
  {cs : I → Block} {tape : I → Tape} {r : I → ℕ}

def View.initial {q : I → Request} (v : View C g) (f : Eval C q) :
    Eval C (fun i => Random.initial (g i) (q i)) := by
  let a := View.pointZero C
  let b := v.top
  let first := (v.value f.right a).realEq f.left.left
  let last := (v.value f.right b).realEq f.left.left
  let both := f.left.both (f.right.both (a.both b))
  let l := f.left.both (f.right.both (a.both a))
  let u := f.left.both (f.right.both (b.both b))
  exact (first.branch l (last.branch u both)).change (fun _ => by simp [Random.initial,bot];rfl)

def View.report {q : I → Job} (v : View C g) (f : Eval C q) :
    Eval C (fun i => Random.report (g i) (q i)) :=
  f.left.right.both (((v.value f.right.left f.right.right.left).realEq f.left.left).both
    (v.witness f.right.left f.right.right.left))

def Device.jobs (v : Device C g) (f : Eval C cs) (p : ∀ i, OrderedGrid (g i))
    (b : Budget C (fun i => (cs i).length*(2*Board.blocks (g i)+1))) :
    Batch C (fun i => Random.jobs (g i) (cs i)) :=
  let h := v.requests f p b
  h.map (fun i => Random.initial (g i)) ((v.toView.localAt h).initial h.eval.items.use.right)

structure Pay (C : Context I X) (g : I → Grid) (cs : I → Block) (tape : I → Tape)
    (r : I → ℕ) where
  per : Short C r
  rows : Budget (C.rebill r) (fun i => blocks (g i)*side (g i)*side (g i))
  cells : Budget (C.rebill r) (fun i => (cs i).length*(2*blocks (g i)+1))
  base : ∀ i, r i ≤ C.vol i
  charge : Budget C (fun i =>
    tailLength (C.level i) (g i) (Random.jobs (g i) (cs i)) (tape i)*(r i+1))

def Pay.next {Z : Type} [Fmt Z] {z : I → Z} (p : Pay C g cs tape r) (f : Eval C z) :
    Pay f.also g cs tape r :=
  ⟨⟨p.per.k,p.per.le⟩,⟨p.rows.k,p.rows.le⟩,⟨p.cells.k,p.cells.le⟩,p.base,
    ⟨p.charge.k,p.charge.le⟩⟩

def Index.reports (v : Index C g) (cap : ∀ i, area (g i)<2^C.level i)
    (f : Eval C cs) (p : ∀ i, OrderedGrid (g i)) (seed : Eval C tape)
    (hs : ∀ i, tape i ∈ tapes (C.level i) (rounds (C.level i))) (pay : Pay C g cs tape r) :
    Batch C (fun i => Random.results (C.level i) (g i) (cs i) (tape i)) := by
  let mass : Budget C (fun i => (cs i).length*(2*Board.blocks (g i)+1)) :=
    ⟨pay.cells.k,fun i => (pay.cells.le i).trans (bill_vol (C.level i) _ (pay.base i))⟩
  let f₀ := v.toDevice.jobs f p mass
  let b := pay.cells.down (b:=fun i => (Random.jobs (g i) (cs i)).length) (by
    intro i; rw [Random.jobs,List.length_map,request_length (p _)]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _))
  let out := v.solve cap f₀ (fun i => jobs_legal (p i) _) seed hs r pay.per pay.rows b pay.charge
  exact out.map (fun i => Random.report (g i)) ((v.toView.localAt out).report out.eval.items.use.right)

def Device.random (v : Device C g) (cap : ∀ i, Board.area (g i)<2^C.level i)
    (f : Eval C cs) (p : ∀ i, OrderedGrid (g i)) (seed : Eval C tape)
    (hs : ∀ i, tape i ∈ tapes (C.level i) (rounds (C.level i))) (pay : Pay C g cs tape r) :
    Batch C (fun i => Random.results (C.level i) (g i) (cs i) (tape i)) := by
  let a := sortedProgram v.deltas v.deltaCost v.room
  let D := a.also
  let f' := f.reuse (D:=D) id D.use.left (fun _ => rfl) (fun _ => le_rfl)
  let s' := seed.reuse (D:=D) id D.use.left (fun _ => rfl) (fun _ => le_rfl)
  let e := v.make.reports cap f' p s' hs (pay.next a)
  exact ⟨a.extend e.eval,⟨e.cost.k,e.cost.le⟩⟩

end RealT4.Circuit
