import RealT4.GapMethod

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered

abbrev ScaleQuery := Window × ℕ
abbrev ScaleCheck := ScaleQuery × ℕ

def scaleValid (g : Grid) (a : Axis) (q : ScaleQuery) :=
  OK g a q.1 ∧ q.2=count g q.1

def scaleProbe (g : Grid) (b : Axis) (q : ScaleCheck) : PQ :=
  ((q.1.1,readReal b (q.2-1)),area g)

def failCheck (g : Grid) (b : Axis) (q : ScaleCheck) (m : ℕ) :=
  if q.2=0 then true else
    decide (128*readReal b (q.2-1) ≤ width g q.1.1 ∧ 65536*m < q.1.2*q.1.2)

variable {g : Grid} {a b : Axis} {q : ScaleCheck}

theorem sampled_ok (bk : Book (arms g a) b) (hj : q.2 ≤ b.2.1) :
    0 ≤ readReal b (q.2-1) :=
  arm_nonneg (bk.mem (by have := length_pos bk;omega))

theorem failCheck_correct (bk : Book (arms g a) b) (ho : scaleValid g a q.1)
    (hj : q.2 ≤ b.2.1) :
    failCheck g b q (rawPairs g a q.1.1 (readReal b (q.2-1)) (area g)) =
      scaleTest g a b q.1.1 q.1.2 q.2 := by
  rw [failCheck,scaleTest]
  unfold failed
  by_cases h : 128*readReal b (q.2-1) ≤ width g q.1.1
  · rw [raw_correct ho.1 (sampled_ok bk hj) (Or.inl h),density_full]
  · simp [h]

end RealT4.Det

namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Det
variable {I X A : Type} [Fmt X] [Fmt A] {C : Context I X} {g : I → Grid}

def Dual.ruler (v : Dual C g) : Extent C (fun i => (v.catalog.ref i).2.1) :=
  ⟨v.catalog.table.right.left,v.catalog.width,v.catalog.length⟩

def Dual.read {j : I → ℕ} (v : Dual C g) (idx : Eval C j) :
    Eval C (fun i => readReal (v.catalog.ref i) (j i)) :=
  let t := Eval.free (C:=C) v.catalog.table
  (t.atD v.catalog.width.small idx v.δ.zeroItem).left

def Dual.localRead {xs : I → List A} (v : Dual C g) (f : Batch C xs)
    {idx : Items xs → ℕ} (j : Eval f.eval.items idx) :
    Eval f.eval.items (fun p => readReal (v.catalog.ref p.val.1) (idx p)) :=
  let t := Eval.localAt (C:=C) v.catalog.table f
  let d := v.toView.localAt f
  let D := f.eval.items
  let s := Tiny.pull (C:=C) (D:=D) (fun p => p.val.1) (fun _ => rfl) v.catalog.width.small
  (t.atD s j d.δ.zeroItem).left

def Dual.inspect {xs : I → List ScaleCheck} (v : Dual C g) (f : Batch C xs)
    {q : Items xs → ScaleCheck} (z : Eval f.eval.items q) :
    Eval f.eval.items (fun p => scaleProbe (g p.val.1) (v.catalog.ref p.val.1) (q p)) :=
  let d := (v.toView.localAt f).d
  let t := v.localRead f (z.right.sub (f.eval.items.const 1))
  (z.left.left.both t).both (d.mul d)

def Dual.decision {xs : I → List A} (v : Dual C g) (f : Batch C xs)
    {q : Items xs → ScaleCheck} {m : Items xs → ℕ}
    (z : Eval f.eval.items q) (hits : Eval f.eval.items m) :
    Eval f.eval.items (fun p => failCheck (g p.val.1) (v.catalog.ref p.val.1) (q p) (m p)) := by
  let D := f.eval.items
  let t := v.localRead f (z.right.sub (D.const 1))
  let w := (v.toView.localAt f).windowWidth z.left.left
  let p := z.left.right
  let owed := ((D.const 65536).mul hits).lt (p.mul p)
  let failed := (t.x128.le w).and owed
  let initial := z.right.eq (D.const 0)
  exact (initial.branch (D.bool true) failed).change (fun h => by
    dsimp only [failCheck]
    apply Bool.eq_iff_iff.mpr
    by_cases h₀ : (q h).2=0 <;> simp [h₀])

def Dual.scaleMethod (v : Dual C g) :
    BatchTest C (fun i => (v.catalog.ref i).2.1) ScaleQuery
      (fun i => scaleValid (g i) (v.delta.ref i))
      (fun i q => scaleTest (g i) (v.delta.ref i) (v.catalog.ref i) q.1 q.2) where
  apply := by
    intro J Y inst D π he hv env qs src valid
    let r := v.pull D π he hv env
    let ask := fun j => scaleProbe (g (π j)) (v.catalog.ref (π j))
    have h := fun j z hz => (valid j z hz).1
    have h' := fun j z hz => (valid j z hz).2
    let counts := r.raw src ask (r.inspect src src.eval.items.use.right)
      (fun j z hz => ⟨(h j z hz).1,sampled_ok (v.catalog.book (π j)) (h' j z hz),le_rfl⟩)
    let values := fun j (z : ScaleCheck) => rawPairs (g (π j)) (v.delta.ref (π j))
      z.1.1 (readReal (v.catalog.ref (π j)) (z.2-1)) (area (g (π j)))
    let both := src.attach values counts (D.const 0)
    let y := both.eval.items.use.right
    let decision := both.map (fun i x => failCheck (g (π i)) (v.catalog.ref (π i)) x.1 x.2)
      (r.decision both y.left y.right)
    refine decision.change ?_
    intro i; rw [List.map_map]
    exact List.map_congr_left (fun q hq =>
      failCheck_correct (v.catalog.book (π i)) (h i q hq) (h' i q hq))

end RealT4.Circuit
