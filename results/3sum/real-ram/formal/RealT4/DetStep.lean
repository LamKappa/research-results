import RealT4.Proposal

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Det

variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid}
  {ws : I → List Focus} {ts : I → List Det.Job}

abbrev Aimed := Focus × Bool × Bool
def aim (x : Aimed) : Explore := ((x.1.1.1.1.1,x.1.2),x.2.2,x.1.1.2)
def selectedMark (g : Grid) (a : Aimed) (j : ℕ) : Mark :=
  if a.2.1 then
    if j<area g then actual (locate (side g) j) else ghost a.1.2 a.2.2 a.1.1.2
  else actual a.1.2

def Eval.aim {x : I → Aimed} (z : Eval C x) : Eval C (fun i => Circuit.aim (x i)) :=
  (z.left.left.left.left.left.both z.left.right).both
    (z.right.right.both z.left.left.right)

def Dual.propose (v : Dual C g) (cap : ∀ i, area (g i)<2^C.level i)
    (f : Batch C ws) (ok : ∀ i, ∀ z ∈ ws i, Ready (g i) (v.delta.ref i) z) :
    Batch C (fun i => (ws i).map (Det.propose (C.level i) (g i) (v.delta.ref i))) := by
  let dirs := v.directions f ok
  let plan := f.attach (fun i => signedChoice (g i)) dirs
    ((C.bool false).both (C.bool false))
  let label := fun i (x : Focus) => ((x,signedChoice (g i) x) : Aimed)
  have hv : ∀ i, ∀ x ∈ (ws i).map (label i), gapValid (g i) (aim x) := by
    intro i x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have h := ok i z hz
    exact ⟨h.1.1.1.geom.cell,h.2.1,h.1.2.1⟩
  let idx := v.seekGap cap plan (fun _ => aim) plan.eval.items.use.right.aim hv
  let address := fun i x => gapIndex (C.level i) (g i) (v.delta.ref i)
    (aim x).1.1 (aim x).1.2 (aim x).2.1 (aim x).2.2
  let both := plan.attach address idx (C.const 0)
  let a := both.eval.items.use.right
  let view := v.toView.localAt both
  let found := view.chosen a.left.aim a.right
  let z := a.left.right.left.branch found (a.left.left.right.actual view.δ)
  let marks := both.map (fun i t => selectedMark (g i) t.1 t.2) z
  exact marks.change (fun _ => by rw [List.map_map,List.map_map];rfl)

def View.update {q : I → Det.Job} {e : I → Mark} (v : View C g) (a : Eval C q) (b : Eval C e) :
    Eval C (fun i => Det.update (g i) (q i) (e i)) := by
  let goal := a.left.left
  let z := v.coord a.right.left b
  let above := a.left.both (a.right.trim true b)
  let below := a.left.both (a.right.trim false b)
  let close := a.left.both (a.right.left.both (b.both b))
  exact ((z.less goal).branch above ((goal.less z).branch below
    (b.right.left.left.branch below close))).change (fun i => by simp [Det.update])

def Dual.advice (v : Dual C g) (cap : ∀ i, area (g i) < 2^C.level i)
    (f : Batch C ts) (ok : ∀ i, ∀ t ∈ ts i, OK (g i) (v.delta.ref i) t.2) :
    Batch C (fun i => (ts i).map (fun t =>
      (Det.count (g i) t.2, choice (C.level i) (g i) (v.delta.ref i) (v.catalog.ref i) t.2))) := by
  let recenter := fun i (t : Det.Job) =>
    focus (C.level i) (g i) (v.delta.ref i) (v.catalog.ref i) t.2
  let focal := v.focusBatch cap f (fun _ t => t.2) f.eval.items.use.right.right ok
  have hv : ∀ i, ∀ z ∈ (ts i).map (recenter i), Ready (g i) (v.delta.ref i) z := by
    intro i z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact focus_ready (ok i y hy) (v.catalog.book i) (cap i)
  let moves := v.propose cap focal hv
  let z := (View.pointZero C).actual v.δ
  let both := focal.attach (fun i => Det.propose (C.level i) (g i) (v.delta.ref i)) moves z
  let x := both.eval.items.use.right
  let result := both.map (fun _ t => (t.1.1.1.2,t.2)) (x.left.left.left.right.both x.right)
  exact result.change (fun _ => by rw [List.map_map,List.map_map];rfl)

def Dual.advance (v : Dual C g) (cap : ∀ i, area (g i) < 2^C.level i)
    (f : Batch C ts) (ok : ∀ i, ∀ t ∈ ts i, OK (g i) (v.delta.ref i) t.2) :
    Batch C (fun i => (ts i).map (Det.step (C.level i) (g i) (v.delta.ref i) (v.catalog.ref i))) := by
  let advice := fun i (t : Det.Job) =>
    (Det.count (g i) t.2,choice (C.level i) (g i) (v.delta.ref i) (v.catalog.ref i) t.2)
  let z := (C.const 0).both ((View.pointZero C).actual v.δ)
  let pairs := f.attach advice (v.advice cap f ok) z
  let dev := v.toView.localAt pairs
  let row := pairs.eval.items.use.right
  let endNow := row.right.left.eq (pairs.eval.items.const 0)
  let update := dev.update row.left row.right.right
  let ans := pairs.map (fun i t => if t.2.1=0 then t.1 else Det.update (g i) t.1 t.2.2)
    ((endNow.branch row.left update).change (fun _ => by simp; rfl))
  exact ans.change (fun _ => by rw [List.map_map]; rfl)

end RealT4.Circuit
