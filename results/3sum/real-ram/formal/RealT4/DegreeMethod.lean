import RealT4.ScaleMethod

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered

abbrev Calibrated := ScaleQuery × ℝ
abbrev DegreeQuery := Calibrated × ℕ
def configured (g : Grid) (a : Axis) (c : Calibrated) :=
  scaleValid g a c.1 ∧ 0 ≤ c.2 ∧ (128*c.2 ≤ width g c.1.1 ∨ count g c.1.1=0)
def degreeProbe (q : DegreeQuery) : PQ := ((q.1.1.1,q.1.2),q.2)
def condition (v : Calibrated) (P F : ℕ) := decide (65536*F ≤ (v.1.2-1)*P)
def check (g : Grid) (a : Axis) (x : Calibrated) :=
  degreeTest g a x.1.1 x.1.2 x.2
def calib (g : Grid) (a b : Axis) (r : Window) : Calibrated :=
  ((r,count g r),threshold g a b r)

variable {g : Grid} {a b : Axis} {r : Window} {q : DegreeQuery}
theorem calibrated (v : OK g a r) (hb : Book (arms g a) b) :
    configured g a (calib g a b r) := by
  refine ⟨⟨v,rfl⟩,?_,?_⟩
  · exact arm_nonneg (hb.mem (trn v hb).1)
  · by_cases hp : 0<count g r
    · exact Or.inl (choose_scale v hb hp).fits
    · exact Or.inr (Nat.eq_zero_of_not_pos hp)

theorem condition_eq (h : configured g a q.1) :
    condition q.1 (prefixSize g q.1.1.1 q.2) (rawPairs g a q.1.1.1 q.1.2 q.2) =
      check g a q.1 q.2 := by
  rw [raw_correct h.1.1 h.2.1 h.2.2];rfl

end RealT4.Det

namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Det
variable {I X A : Type} [Fmt X] [Fmt A] {C : Context I X} {g : I → Grid}

def Dual.degreeMethod (v : Dual C g) :
    BatchTest C (fun i => area (g i)) Calibrated
      (fun i => configured (g i) (v.delta.ref i))
      (fun i => check (g i) (v.delta.ref i)) where
  apply := by
    intro J Y inst D π he hv env qs src valid
    let r := v.pull D π he hv env
    let x := src.eval.items.use.right
    let p := r.upto src (fun _ z => (z.1.1.1,z.2))
       (x.left.left.left.both x.right) (fun j z hz => ⟨(valid j z hz).1.1.1,(valid j z hz).2⟩)
    let w := r.raw src (fun _ => degreeProbe)
      ((x.left.left.left.both x.left.right).both x.right)
      (fun j z hz => ⟨(valid j z hz).1.1.1,(valid j z hz).1.2.1,(valid j z hz).2⟩)
    let size := fun j (z : DegreeQuery) => prefixSize (g (π j)) z.1.1.1 z.2
    let hits := fun j (z : DegreeQuery) =>
      rawPairs (g (π j)) (v.delta.ref (π j)) z.1.1.1 z.1.2 z.2
    let pair := Batch.zipWith (u:=size) (v:=hits) qs p w (D.const 0)
    let both := src.attach (fun i z => (size i z,hits i z)) pair (View.pointZero D)
    let d := both.eval.items
    let y := d.use.right
    let F := (d.const 65536).mul y.right.right
    let N := (y.left.left.left.right.sub (d.const 1)).mul y.right.left
    let cmp := (N.lt F).not.change (fun _ => not_less_nat _ _)
    let ans := both.map (fun _ z => condition z.1.1 z.2.1 z.2.2) cmp
    refine ans.change ?_
    intro j
    rw [List.map_map]
    exact List.map_congr_left (fun z hz => condition_eq (valid j z hz).1)

variable {xs : I → List A}

def Dual.calibrate (v : Dual C g) (f : Batch C xs)
    (q : I → A → Window) (gen : Eval f.eval.items (fun p => q p.val.1 p.val.2))
    (ok : ∀ i, ∀ x ∈ xs i, OK (g i) (v.delta.ref i) (q i x)) :
    Batch C (fun i => (xs i).map (fun x =>
      calib (g i) (v.delta.ref i) (v.catalog.ref i) (q i x))) := by
  let sizes := v.size f q gen ok
  let windows := f.map q gen
  let n := fun i x => Det.count (g i) (q i x)
  let qs := Batch.zipWith (u:=q) (v:=n) xs windows sizes (C.const 0)
  have valid : ∀ i, ∀ z ∈ (xs i).map (fun x => (q i x,n i x)),
      scaleValid (g i) (v.delta.ref i) z := by
    intro i z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact ⟨ok _ _ hy,rfl⟩
  let idx := v.scaleMethod.seek v.ruler qs valid
  let ids := fun i (z : ScaleQuery) =>
    level (g i) (v.delta.ref i) (v.catalog.ref i) z.1 z.2
  let both := qs.attach ids idx (C.const 0)
  let y := both.eval.items.use.right
  let res := both.map (fun i p => (p.1,readReal (v.catalog.ref i) p.2))
    (y.left.both (v.localRead both y.right))
  exact res.change (fun _ => by rw [List.map_map,List.map_map];rfl)

def Dual.findHeavy (v : Dual C g) (cap : ∀ i, area (g i)<2^C.level i)
    (f : Batch C xs) (q : I → A → Calibrated)
    (gen : Eval f.eval.items (fun p => q p.val.1 p.val.2))
    (ok : ∀ i, ∀ x ∈ xs i, configured (g i) (v.delta.ref i) (q i x)) :
    Batch C (fun i => (xs i).map (fun x =>
      safePosition (side (g i)) (Search.seek (C.level i) (area (g i))
        (check (g i) (v.delta.ref i) (q i x))))) := by
  let idx := v.degreeMethod.ask (v.areaExtent cap) f q gen ok
  let d := (v.toView.localAt idx).d
  let p := idx.eval.items.use.right
  let actual := d.locate p
  let result := idx.map (fun i j => safePosition (side (g i)) j)
    (((p.lt (d.mul d)).branch actual (View.pointZero _)).change (fun _ => by
       simp [safePosition,bot];rfl))
  exact result.change (fun _ => by rw [List.map_map];rfl)

end RealT4.Circuit
