import RealT4.PairForm

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Det
variable {I X A : Type} [Fmt X] [Fmt A] {C : Context I X} {g : I → Grid}

theorem Dual.pairPart_total (v : Dual C g) (above : Bool) (i : I) (q : PQ)
    (ok : OK (g i) (v.delta.ref i) q.1.1)
    (ht : 0 ≤ q.1.2) (hj : q.2 ≤ area (g i)) :
    tally (double (g i)) (double (g i)) ((v.pairPart above).value i) q =
    total (square (side (g i))) (fun p => total (square (side (g i))) (fun y =>
      (if above then belowBoth else belowEither) (g i) q.1.1 p y *
        pairWeight (g i) (v.delta.ref i) q.1.1 q.1.2 q.2 p y)) := by
  let e := if above then (pwindow C).k2.k2.k1 else (pwindow C).k2.k1.k1
  have he : fine (side (g i)) (e.val i q) := by
    unfold e;split;exact ok.right.1;exact ok.left.1
  apply doubleTotal _ e _ _ _ ok.geom.cell he
  intro p y hp hy
  rw [Form.times_val]
  have hs := v.what_val above i q p y ok hp hy
  have hw := v.weight_val i q (e.val i q) p y ok.geom.cell hp hy ht hj
  cases above <;> exact congrArg₂ (·*·) hs hw

theorem Dual.pair_total (v : Dual C g) (i : I) (q : PQ)
    (ok : OK (g i) (v.delta.ref i) q.1.1)
    (ht : 0 ≤ q.1.2) (hj : q.2 ≤ area (g i)) :
    (tally (double (g i)) (double (g i)) (v.pairForm.value i) q).toNat =
      rawPairs (g i) (v.delta.ref i) q.1.1 q.1.2 q.2 := by
  have h : tally (double (g i)) (double (g i)) (v.pairForm.value i) q =
      tally (double (g i)) (double (g i)) ((v.pairPart true).value i) q -
      tally (double (g i)) (double (g i)) ((v.pairPart false).value i) q := by
    simp only [pairForm,tally,Form.minus_val,total_minus]
  rw [h,v.pairPart_total _ _ _ ok ht hj,v.pairPart_total _ _ _ ok ht hj]
  simp only [rawPairs,sub_mul,total_minus,Bool.false_eq_true,ite_false,ite_true]

variable {xs : I → List A}

def Dual.raw (v : Dual C g) (f : Batch C xs)
    (q : I → A → PQ) (gen : Eval f.eval.items (fun p => q p.val.1 p.val.2))
    (valid : ∀ i, ∀ t ∈ xs i,
      OK (g i) (v.delta.ref i) (q i t).1.1 ∧ 0 ≤ (q i t).1.2 ∧ (q i t).2 ≤ area (g i)) :
    Batch C (fun i => (xs i).map (fun t =>
      rawPairs (g i) (v.delta.ref i) (q i t).1.1 (q i t).1.2 (q i t).2)) := by
  let a := f.map q gen
  let got := v.pairForm.compute v.room v.δ v.pos v.allPairs v.allPairs a.eval v.pairs v.pairs a.cost
  let z := got.map (a.cost.down (by simp)) (fun _ x => x.toNat) got.items.use.right.natural
  refine ⟨z.change ?_,f.cost.down (fun _ => (List.length_map _).le)⟩
  intro i
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x hx
  obtain ⟨ho,ht,hj⟩ := valid i x hx
  exact v.pair_total i (q i x) ho ht hj

def Dual.upto (v : Dual C g) (f : Batch C xs)
    (q : I → A → Query) (gen : Eval f.eval.items (fun p => q p.val.1 p.val.2))
    (valid : ∀ i, ∀ t ∈ xs i, OK (g i) (v.delta.ref i) (q i t).1 ∧ (q i t).2 ≤ area (g i)) :
    Batch C (fun i => (xs i).map (fun t => prefixSize (g i) (q i t).1 (q i t).2)) := by
  let b := v.amt.down (b:=fun i => (rows (g i)).length) (by simp)
  let a := f.map q gen
  let got := v.massForm.compute v.room v.δ v.pos v.all v.all a.eval b b a.cost
  let z := got.map (a.cost.down (by simp)) (fun _ x => x.toNat) got.items.use.right.natural
  refine ⟨z.change ?_,f.cost.down (fun _ => (List.length_map _).le)⟩
  intro i
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x hx
  obtain ⟨ho,hj⟩ := valid i x hx
  exact v.mass_total i (q i x) ho hj

def Dual.size (v : Dual C g) (f : Batch C xs)
    (q : I → A → Window) (gen : Eval f.eval.items (fun p => q p.val.1 p.val.2))
    (valid : ∀ i, ∀ t ∈ xs i, OK (g i) (v.delta.ref i) (q i t)) :
    Batch C (fun i => (xs i).map (fun t => Det.count (g i) (q i t))) := by
  let d := (v.toView.localAt f).d
  let u := v.upto f (fun i t => (q i t,area (g i))) (gen.both (d.mul d))
    (fun i t ht => ⟨valid i t ht,le_rfl⟩)
  exact u.change (fun i => List.map_congr_left (fun _ _ => prefix_full _ _))

end RealT4.Circuit
