import RealT4.Dot

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.AP

variable {I X : Type} [Fmt X] {C : Context I X}
  {A B : I → List Edge} {Q : I → List Ask} {δ : I → ℝ}

def Eval.sources (a : Eval C A) (h : Budget C (fun i => (A i).length)) :
    Eval C (fun i => (A i).map source) := by
  apply a.map h (fun _ => source)
  let x := a.items.use.right
  exact x.left.both (x.right.left.both ((a.items.const 0).both x.right.right))

def Eval.targets (a : Eval C A) (h : Budget C (fun i => (A i).length)) :
    Eval C (fun i => (A i).map target) := by
  apply a.map h (fun _ => target)
  let x := a.items.use.right
  exact x.right.left.both (x.left.both x.right.right)

def Eval.dots (tick : Eval C δ) (pos : ∀ i, 0 < δ i) (a : Eval C A) (b : Eval C B)
    (q : Eval C Q)
    (la : Budget C (fun i => (A i).length)) (lb : Budget C (fun i => (B i).length))
    (lq : Budget C (fun i => (Q i).length)) (w : Short C C.vol) :
    Eval C (fun i => entries (A i) (B i) (Q i)) := by
  let sa := la.small w
  let sb := lb.small w
  let sq := lq.small w
  let k := C.w+1+a.k+b.k+q.k+sa.k+sb.k+sq.k
  let u := fun i => upper (C.level i) k
  have ok : ∀ i, RawOK (u i) 1 ((A i).map source) ((B i).map target) (Q i) := by
    intro i
    apply as_ready
    · exact input_mono (a.safe i) (words_mono _ (show C.w+1+a.k ≤ k by unfold k;omega))
    · exact input_mono (b.safe i) (words_mono _ (show C.w+1+b.k ≤ k by unfold k;omega))
    · exact input_mono (q.safe i) (words_mono _ (show C.w+1+q.k ≤ k by unfold k;omega))
    · exact (sa.le i).trans (words_mono _ (show sa.k ≤ k by unfold k;omega))
    · exact (sb.le i).trans (words_mono _ (show sb.k ≤ k by unfold k;omega))
    · exact (sq.le i).trans (words_mono _ (show sq.k ≤ k by unfold k;omega))
  let header := (((C.h.add (C.const 1)).mul (C.const k)).both ((C.const 1).both tick))
  let raw := header.both (q.both ((b.targets lb).both (a.sources la)))
  let out := fun i => (entries (A i) (B i) (Q i)).map (fun z => [z])
  have runAP : ∀ i, Runs (cap (u i)) multiply ((u i,1,δ i),Q i,(B i).map target,(A i).map source)
      (out i) (mainBound (u i) (A i).length (B i).length (Q i).length 1) := by
    intro i
    have hs := ((ok i).certified (pos i)).1
    rw [as_entries,List.length_map,List.length_map] at hs
    exact hs
  let got := raw.chip multiply out (dotTime k la lb lq sq) (shortCap C k) runAP
  apply got.chip flattenOne _
    ((Budget.const C 30).add (lq.times (Budget.const C.unit 40))) (Short.const C 0)
  intro i
  have h := flattenOne_runs (M:=0) (entries (A i) (B i) (Q i))
  rw [show (entries (A i) (B i) (Q i)).length=(Q i).length by simp [entries]] at h
  exact h

end RealT4.Circuit
