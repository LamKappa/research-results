import RealT4.SelectRank

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board
variable {I X A : Type} [Fmt X] [Fmt A] {C : Context I X} {g : I → Grid}
  {xs : I → List A}

def Index.countMap (v : Index C g) (f : Batch C xs)
    (q : I → A → Rectangle)
    (gen : Eval f.eval.items (fun p => q p.val.1 p.val.2))
    (valid : ∀ i, ∀ x ∈ xs i, Board.good (g i) (q i x).1 ∧ (q i x).2 ≤ area (g i)) :
    Batch C (fun i => (xs i).map (fun x =>
      cumulative (g i) (q i x).1 (q i x).2)) := by
  let data := f.map q gen
  have hs : ∀ i, ∀ z ∈ (xs i).map (q i), Board.good (g i) z.1 ∧ z.2 ≤ area (g i) := by
    intro i z he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact valid i x hx
  exact ⟨(v.count data.eval data.cost hs).change (fun _ => by rw [List.map_map];rfl),
    f.cost.down (fun _ => (List.length_map _).le)⟩

def Index.mass (v : Index C g) (f : Batch C xs)
    (q : I → A → Interval)
    (gen : Eval f.eval.items (fun p => q p.val.1 p.val.2))
    (valid : ∀ i, ∀ x ∈ xs i, Board.good (g i) (q i x)) :
    Batch C (fun i => (xs i).map (fun x => (window (g i) (q i x)).length)) := by
  let d := (v.toView.localAt f).d
  let p := v.countMap f (fun i x => (q i x,area (g i)))
    (gen.both (d.mul d)) (fun i x hx => ⟨valid i x hx,le_rfl⟩)
  exact p.change (fun i => List.map_congr_left (fun _ _ => cumulative_all _ _))

theorem not_less_nat (x y : ℕ) : (!decide (x<y)) = decide (y≤x) := by
  by_cases he : x<y
  · simp [he,not_le.mpr he]
  · simp [he,le_of_not_gt he]

def Index.selectTest (v : Index C g) :
    BatchTest C (fun i => area (g i)) Rectangle
      (fun i q => Board.good (g i) q.1)
      (fun i q => Board.selectTest (side (g i)) (window (g i) q.1) q.2) where
  apply := by
    intro J Y inst D π h hv env ys rows ok
    let t := v.pull D π h hv env
    let a := rows.eval.items.use.right
    let ask := fun (_ : J) (r : Rectangle × ℕ) => (r.1.1,r.2)
    let p := t.countMap rows ask (a.left.left.both a.right) ok
    let c := fun j (r : Rectangle × ℕ) => cumulative (g (π j)) r.1.1 r.2
    let add := rows.attach c p (D.const 0)
    let it := add.eval.items.use.right
    let result := add.map (fun _ (r : (Rectangle × ℕ) × ℕ) =>
        decide (r.2 ≤ r.1.1.2))
      ((it.left.left.right.lt it.right).not.change (fun _ => not_less_nat _ _))
    exact result.change (fun _ => by rw [List.map_map];rfl)

def Eval.locate {d j : I → ℕ} (p : Eval C d) (t : Eval C j) :
    Eval C (fun i => Board.locate (d i) (j i)) :=
  (t.div p).both (t.mod p)

def Index.pickMap (v : Index C g) (s : Extent C (fun i => area (g i)))
    (f : Batch C xs) (q : I → A → Rectangle)
    (gen : Eval f.eval.items (fun p => q p.val.1 p.val.2))
    (valid : ∀ i, ∀ x ∈ xs i, Board.good (g i) (q i x).1) :
    Batch C (fun i => (xs i).map (fun x => pick (s.width.n i) (g i) (q i x).1 (q i x).2)) := by
  let req := f.map q gen
  have hv : ∀ i, ∀ z ∈ (xs i).map (q i), Board.good (g i) z.1 := by
    intro i z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact valid _ _ hx
  let hits := v.selectTest.seek s req hv
  let d := (v.toView.localAt hits).d
  let pairs := hits.map (fun i j => Board.locate (side (g i)) j)
    (d.locate hits.eval.items.use.right)
  exact pairs.change (fun _ => by rw [List.map_map,List.map_map];rfl)

end RealT4.Circuit
