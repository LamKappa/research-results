import RealT4.Join

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine
variable {I X A B Q : Type} [Fmt X] [Fmt A] [Fmt B] [Fmt Q]
  {C : Context I X} {L : I → List A} {R : I → List B} {T : I → List Q}
  {δ : I → ℝ}

def Eval.ask {xs : I → List Edge} (e : Eval C xs) (b : Budget C (fun i => (xs i).length)) :
    Eval C (fun i => (xs i).map Circuit.ask) :=
  e.map b (fun _ => Circuit.ask) (e.items.use.right.left.both e.items.use.right.right.left)

def Eval.lastWeight {xs : I → List Edge} (e : Eval C xs)
    (b : Budget C (fun i => (xs i).length)) :
    Eval C (fun i => (xs i).map (fun x => x.2.2)) :=
  e.map b (fun _ x => x.2.2) e.items.use.right.right.right

def Form.applySlice (F : Form C A B Q) (en : Eval C F.n) (w : Short C C.vol)
    (tick : Eval C δ) (pos : ∀ i, 0 < δ i)
    (l : Eval C L) (r : Eval C R) (t : Eval C T)
    (bl : Budget C (fun i => (L i).length)) (br : Budget C (fun i => (R i).length))
    (bt : Budget C (fun i => (T i).length)) :
    Eval (codeEach C F.n en)
      (fun j => (T j.val.1).map (F.slice L R j.val.1 j.val.2)) := by
  let D := codeEach C F.n en
  let x := F.a.map en l bl
  let y := F.b.map en r br
  let z := F.q.map en t bt
  let P := fun j : Turns F.n => T j.val.1
  let Z := fun j : Turns F.n => F.q.atLevel j.val.1 j.val.2
  let sz : Budget D (fun j => (P j).length) := ⟨bt.k,fun j => bt.le j.val.1⟩
  let bz := sz.down (b:=fun j => ((P j).map (Z j)).length) (by simp)
  let asks := z.ask bz
  let weights := z.lastWeight bz
  let xs := fun j : Turns F.n => (L j.val.1).map (F.a.atLevel j.val.1 j.val.2)
  let ys := fun j : Turns F.n => (R j.val.1).map (F.b.atLevel j.val.1 j.val.2)
  let bx : Budget D (fun j => (xs j).length) :=
    ⟨bl.k,fun j => (List.length_map _).le.trans (bl.le j.val.1)⟩
  let bys : Budget D (fun j => (ys j).length) :=
    ⟨br.k,fun j => (List.length_map _).le.trans (br.le j.val.1)⟩
  let a := (tick.per en).dots (fun j => pos j.val.1) x y asks bx bys
    (bz.down (by simp [P])) ⟨w.k,fun j => w.le j.val.1⟩
  let raw := fun (j : Turns F.n) q => dot (xs j) (ys j) (ask (Z j q))
  let factors := fun (j : Turns F.n) q => (Z j q).2.2
  let da := a.change (y':=fun j => (P j).map (raw j))
    (fun i => by simp [entries,raw,xs,ys,P,Z,Function.comp_def])
  let dw := weights.change (y':=fun j => (P j).map (factors j))
    (fun i => by simp [P,Z,factors,Function.comp_def])
  exact (Eval.iRowMul P raw factors da dw sz).change
    (fun j => List.map_congr_left (fun q _ => (kernel_at _ _ _ _ _ _).symm))

/-- Compile an entire batch. One call for each simultaneous depth choice.
The number of depths is paid for by the proven Tiny bound. -/
def Form.compute (F : Form C A B Q) (w : Short C C.vol)
    (tick : Eval C δ) (pos : ∀ i, 0 < δ i)
    (l : Eval C L) (r : Eval C R) (t : Eval C T)
    (bl : Budget C (fun i => (L i).length)) (br : Budget C (fun i => (R i).length))
    (bt : Budget C (fun i => (T i).length)) :
    Eval C (fun i => (T i).map (tally (L i) (R i) (F.value i))) := by
  let a := Eval.free (C:=C) F.depth
  let body := F.applySlice a w tick pos l r t bl br bt
  exact (a.sumRows F.small t bt (F.slice L R) body).change
    (fun i => List.map_congr_left (fun q _ => (F.sum_eq _ _ i q).symm))

end RealT4.Circuit
