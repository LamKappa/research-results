import RealT4.Trivial

/-! Manufacture a zero real using subtraction of an input from itself.
No zero or tick is read from auxiliary input. The nonempty guard is explicit. -/
noncomputable section
namespace RealT4.Machine
open RealT4.Ordered

def oneZeroG : Gate (ℕ × Item × List ℝ) (List ℝ) :=
  .cons (.sub (.fst (.fst R)) (.fst (.fst R))) .nil

def oneZero : Code Block (List ℝ) :=
  .seq (.gate (.pair (.lit 0) (.pair .arg .nil))) (.scan (.gate oneZeroG))

theorem oneZero_runs (M : ℕ) (a : Block) (hp : 0 < a.length) :
    Runs M oneZero a [0] (12+20*a.length) := by
  have step : ∀ (x : Item) (l : List ℝ),
      Runs M (.gate oneZeroG) (0,x,l) [0] 15 :=
    fun _ _ => .gate (by simp [oneZeroG,Gate.val]) (by simp [oneZeroG,Gate.safe]) (by decide)
  have empty : ∀ xs : Block, Runs M (.scan (.gate oneZeroG))
      (0,xs,[0]) [0] (1+20*xs.length) := by
    intro xs
    induction xs with
    | nil => exact .scanNil le_rfl
    | cons a xs ih => exact .scanCons (step _ _) ih (by rw [List.length_cons];omega)
  cases a with
  | nil => simp at hp
  | cons x xs =>
    exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 6))
      (.scanCons (step _ _) (empty xs) le_rfl) (by simp only [List.length_cons];omega)

end RealT4.Machine

namespace RealT4.Circuit
open RealT4.Machine RealT4.Ordered RealT4.Board
variable {I X Y : Type} [Fmt X] [Fmt Y] {C : Context I X}
  {xs : I → Block} {y : I → List Y} {x : I → Instance}

def Context.zeroCtx (C : Context I X) : Context I (X × ℝ) :=
  ⟨C.level,C.vol,fun i => (C.data i,0),C.w,fun i => ⟨C.valid i,trivial⟩⟩

def Eval.givenZero (f : Eval C xs) (b : Budget C (fun i => (xs i).length))
    (hp : ∀ i, 0 < (xs i).length) (g : Eval C.zeroCtx y) : Eval C y := by
  let z := f.chip oneZero (fun _ => [(0:ℝ)])
    (((Budget.const C 12).add (b.times (Budget.const C.unit 20))).down
      (b:=fun i => 12+20*(xs i).length) (by intro;omega)) (Short.const C 0)
    (fun i => oneZero_runs _ _ (hp i))
  let first : Code ((ℕ × X) × List ℝ) ((ℕ × X) × List ℝ × List Y) :=
    .gate (.pair L (.pair R .nil))
  let body : Code ((ℕ × X) × ℝ × List Y) (List Y) :=
    .seq (.gate (.pair (.fst L) (.pair (.snd L) (.fst R)))) g.code
  let k := z.k+g.k+40
  refine ⟨.bind z.code (.seq first (.scan body)),k,fun i => ?_⟩
  let c := bill (C.level i) (C.vol i) z.k
  let d := bill (C.level i) (C.vol i) g.k
  apply Runs.bind (y:=[(0:ℝ)]) (a:=c) (b:=d+35)
  · exact z.atCap (by unfold k;omega) _
  · apply Runs.seq (y:=(C.entry i,[(0:ℝ)],([] : List Y))) (a:=9) (b:=d+25)
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · refine Runs.scanCons (z:=y i) (b:=d+15) (c:=1) ?_ (.scanNil le_rfl) (by omega)
      exact Runs.seq (b:=d) (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 14))
        (g.atCap (show g.k ≤ k by unfold k;omega) i) (by omega)
    · omega
  · have he := b_more (C.level i) (C.vol i) z.k g.k 36
    exact le_trans (show c+(d+35)+1 ≤ c+d+36 by omega) (he.trans (bill_mono _ _ (by unfold k;omega)))

def Eval.abs {r : I → ℝ} (f : Eval C r) : Eval C (fun i => |r i|) :=
  let zero := f.minus f
  ((f.less zero).branch (zero.minus f) f).change (fun i => by
    by_cases he : r i<0
    · simp [he,abs_of_neg he]
    · simp [he,abs_of_nonneg (le_of_not_gt he)])

def Eval.magnitude (f : Eval C xs) (b : Budget C (fun i => (xs i).length))
    (z : Eval C (fun _ => (0:ℝ))) : Eval C (fun i => zeroSum (xs i)) := by
  let v := fun (_ : I) => zeroSum
  let s : AccOK C xs v := ⟨0,fun _ _ _ => trivial⟩
  let a := (f.scans s).use.right
  exact f.fold v s z b (a.left.left.abs.plus a.right)

def Eval.unitScale (f : Eval C x)
    (ha : Budget C (fun i => (A (x i)).length))
    (hb : Budget C (fun i => (B (x i)).length))
    (z : Eval C (fun _ => (0:ℝ))) : Eval C (fun i => Board.unitScale (x i)) :=
  (f.left.magnitude ha z).plus (f.right.left.magnitude hb z)

def Eval.marks (f : Eval C x) (hc : Budget C (fun i => (Board.C (x i)).length))
    (z : Eval C.unit (fun _ => (0:ℝ))) (q : Eval C.unit x) :
    Batch C (fun i => Board.marks (x i)) := by
  let ts : Batch C (fun i => Board.C (x i)) := ⟨f.right.right,hc⟩
  let d := Eval.localAt (C:=C) z ts
  let y := Eval.localAt (C:=C) q ts
  let t := ts.eval.items.use.right
  let a := y.left.headD d.zeroItem
  let b := y.right.left.headD d.zeroItem
  exact ts.map (fun i t => (t.2,decide (t.1=0),((A (x i)).headD Ordered.zeroItem).2,
    ((B (x i)).headD Ordered.zeroItem).2)) (t.right.both
      ((t.left.realEq d).both (a.right.both b.right)))

end RealT4.Circuit
