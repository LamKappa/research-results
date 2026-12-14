import RealT4.BridgeForm

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Det

variable {I X A Q : Type} [Fmt X] [Fmt A] [Fmt Q] {C : Context I X} {g : I → Grid}
  {xs : I → List A}

def BatchTest.ask {n : I → ℕ} {ok : I → Q → Prop} {test : I → Q → ℕ → Bool}
    (b : BatchTest C n Q ok test) (s : Extent C n) (data : Batch C xs) (q : I → A → Q)
    (gen : Eval data.eval.items (fun p => q p.val.1 p.val.2))
    (hv : ∀ i, ∀ x ∈ xs i, ok i (q i x)) :
    Batch C (fun i => (xs i).map (fun x => Search.seek (s.width.n i) (n i) (test i (q i x)))) := by
  let wanted := data.map q gen
  have hq : ∀ i, ∀ z ∈ (xs i).map (q i), ok i z := by
    intro i z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hv i x hx
  exact (b.seek s wanted hq).change (fun _ => by rw [List.map_map];rfl)

def askGap (g : Grid) (a : Axis) (q : Explore) :=
  gapTest g a q.1.1 q.1.2 q.2.1 q.2.2

def gapValid (g : Grid) (q : Explore) :=
  fine (blocks g) q.1.1 ∧ fine (side g) q.1.2 ∧ 0≤q.2.2

def Dual.gapMethod (v : Dual C g) :
    BatchTest C (fun i => area (g i)) Explore (fun i => gapValid (g i))
      (fun i => askGap (g i) (v.delta.ref i)) where
  apply := by
    intro J Y inst D π he hv env qs src valid
    let t := v.pull D π he hv env
    let b := t.amt.down (b:=fun i => (rows (g (π i))).length) (by simp)
    let result := t.gapForm.compute t.room t.δ t.pos t.all t.all src.eval b b src.cost
    let cost := src.cost.down (b:=fun i => ((qs i).map (tally (rows (g (π i))) (rows (g (π i)))
      (t.gapForm.value i))).length) (by simp)
    let next := result.map cost (fun _ w => decide (w.toNat ≤ 0))
      ((((result.items.const 0).lt result.items.use.right.natural).not).change
        (fun _ => not_less_nat _ _))
    refine ⟨next.change ?_,src.cost.down (fun _ => (List.length_map _).le)⟩
    intro i
    rw [List.map_map]
    apply List.map_congr_left
    intro z hz
    obtain ⟨⟨hc,hx,ht⟩,hj⟩ := valid i z hz
    dsimp only [Function.comp_def]
    rw [t.gap_total i z hc hx ht hj];rfl

def Dual.seekGap (v : Dual C g) (cap : ∀ i, area (g i)<2^C.level i)
    (data : Batch C xs) (q : I → A → Explore)
    (gen : Eval data.eval.items (fun p => q p.val.1 p.val.2))
    (hv : ∀ i, ∀ x ∈ xs i, gapValid (g i) (q i x)) :
    Batch C (fun i => (xs i).map (fun x =>
      gapIndex (C.level i) (g i) (v.delta.ref i)
        (q i x).1.1 (q i x).1.2 (q i x).2.1 (q i x).2.2)) :=
  v.gapMethod.ask (v.areaExtent cap) data q gen hv

def Eval.actual {p : I → Pt} {t : I → ℝ} (f : Eval C p) (r : Eval C t) :
    Eval C (fun i => Det.actual (p i)) :=
  f.both (((C.bool false).both (C.bool false)).both ((r.minus r).change (fun _ => sub_self _)))

def Eval.ghost {p : I → Pt} {t : I → ℝ} {b : I → Bool} (f : Eval C p) (dir : Eval C b)
    (r : Eval C t) : Eval C (fun i => Det.ghost (p i) (b i) (t i)) :=
  f.both (((C.bool true).both dir).both r)

def View.chosen {e : I → Explore} {j : I → ℕ} (v : View C g) (f : Eval C e) (z : Eval C j) :
    Eval C (fun i =>
      if j i<area (g i) then Det.actual (Board.locate (side (g i)) (j i))
      else Det.ghost (e i).1.2 (e i).2.1 (e i).2.2) :=
  ((z.lt (v.d.mul v.d)).branch ((v.d.locate z).actual v.δ)
    (f.left.right.ghost f.right.left f.right.right)).change (fun _ => by simp [area]; rfl)

def View.coord {cell : I → Pt} {e : I → Mark} (v : View C g) (p : Eval C cell) (f : Eval C e) :
    Eval C (fun i => coordinate (g i) (cell i) (e i)) :=
  let x := v.value p f.left
  let shift := f.right.right.x6
  f.right.left.left.branch (f.right.left.right.branch (x.plus shift) (x.minus shift)) x

def View.windowWidth {r : I → Window} (v : View C g) (f : Eval C r) :
    Eval C (fun i => Det.width (g i) (r i)) :=
  (v.coord f.left f.right.right).minus (v.coord f.left f.right.left)

end RealT4.Circuit
