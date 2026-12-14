import RealT4.PairIdentity

namespace RealT4.Det
open RealT4.Board

abbrev PQ := (Window × ℝ) × ℕ

theorem exchange {A B : Type} (l : List A) (r : List B) (f : A → B → ℤ) :
    total l (fun a => total r (f a)) = total r (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => exact (total_zero (by simp)).symm
  | cons x xs ih =>
    simp only [total_cons,ih]
    exact List.sum_map_add.symm

theorem transpose (d : ℕ) (f : Pt → Pt → ℤ) :
    total (square d ×ˢ square d) (fun t =>
      f (t.1.1,t.2.1) (t.1.2,t.2.2)) =
    total (square d) (fun p => total (square d) (f p)) := by
  unfold square
  simp_rw [total_prod]
  apply total_congr
  intro x _
  exact exchange _ _ (fun y z => total (List.range d) (fun w => f (x,z) (y,w)))

end RealT4.Det

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Det

variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid}

def pwindow (C : Context I X) := (Field.self C PQ).k1.k1
def pscale (C : Context I X) := (Field.self C PQ).k1.k2
def psize (C : Context I X) := (Field.self C PQ).k2

def Dual.what (v : Dual C g) (above : Bool) : Predicate C Pt PQ :=
  let e := if above then (pwindow C).k2.k2 else (pwindow C).k2.k1
  let a := v.beforeCut (firstPoint C) e (!above)
  let b := v.beforeCut (secondPoint C) e (!above)
  if above then a.times b else ((a.compl).times (b.compl)).compl

def Dual.weight (v : Dual C g) : Predicate C Pt PQ :=
  (v.near (firstPoint C) (secondPoint C) (pscale C)).times
    (v.prefix (firstPoint C) (psize C))

def Dual.pairPart (v : Dual C g) (above : Bool) : Predicate C Pt PQ :=
  ((v.what above).times v.weight).anchor (pwindow C).k1
    (if above then (pwindow C).k2.k2.k1 else (pwindow C).k2.k1.k1)

def Dual.pairForm (v : Dual C g) : Predicate C Pt PQ :=
  (v.pairPart true).minus (v.pairPart false)

def atLeft (c e x y : Pt) : Row Pt := ((c.1,e.1),(x.1,y.1))
def atRight (c e x y : Pt) : Row Pt := ((c.2,e.2),(x.2,y.2))

theorem doubleTotal (F : Predicate C Pt PQ) (e : Field C PQ Pt)
    (i : I) (w : Grid) (q : PQ) (hc : fine (blocks w) q.1.1.1) (he : fine (side w) (e.val i q))
    (f : Pt → Pt → ℤ)
    (h : ∀ p y, fine (side w) p → fine (side w) y →
      F.value i (atLeft q.1.1.1 (e.val i q) p y) (atRight q.1.1.1 (e.val i q) p y) q=f p y) :
    tally (double w) (double w) ((F.anchor (pwindow C).k1 e).value i) q =
      total (square (side w)) (fun p => total (square (side w)) (f p)) := by
  unfold double
  rw [Form.anchor_total _ _ _ _ _ _ _ hc he,←transpose]
  apply total_congr
  rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ hm
  obtain ⟨hx,hy⟩ := List.mem_product.mp hm
  obtain ⟨hi,hj⟩ := square_mem.mp hx
  obtain ⟨hk,hl⟩ := square_mem.mp hy
  exact h (i,k) (j,l) ⟨hi,hk⟩ ⟨hj,hl⟩

theorem Dual.weight_val (v : Dual C g) (i : I) (q : PQ) (e x y : Pt)
    (hc : fine (blocks (g i)) q.1.1.1) (hx : fine (side (g i)) x) (hy : fine (side (g i)) y)
    (ht : 0 ≤ q.1.2) (hj : q.2 ≤ area (g i)) :
    v.weight.value i (atLeft q.1.1.1 e x y) (atRight q.1.1.1 e x y) q =
      pairWeight (g i) (v.delta.ref i) q.1.1 q.1.2 q.2 x y := by
  rw [weight,Form.times_val]
  exact congrArg₂ (·*·) (v.near_value (firstPoint C) (secondPoint C) (pscale C)
      i (atLeft q.1.1.1 e x y) (atRight q.1.1.1 e x y) q hc hx hy ht)
    (v.prefix_val (firstPoint C) (psize C) i
      (atLeft q.1.1.1 e x y) (atRight q.1.1.1 e x y) q hx hj)

theorem Dual.what_val (v : Dual C g) (above : Bool) (i : I) (q : PQ) (x y : Pt)
    (ok : OK (g i) (v.delta.ref i) q.1.1)
    (hx : fine (side (g i)) x) (hy : fine (side (g i)) y) :
    let e := if above then q.1.1.2.2 else q.1.1.2.1
    (v.what above).value i (atLeft q.1.1.1 e.1 x y) (atRight q.1.1.1 e.1 x y) q =
      (if above then belowBoth else belowEither) (g i) q.1.1 x y := by
  let em := if above then (pwindow C).k2.k2 else (pwindow C).k2.k1
  let e := em.val i q
  let a := atLeft q.1.1.1 e.1 x y
  let b := atRight q.1.1.1 e.1 x y
  have he : Certified (g i) (v.delta.ref i) q.1.1.1 (em.val i q) := by
    unfold em;split;exact ok.right;exact ok.left
  have hp := v.beforeCut_value (firstPoint C) em (!above) i a b q ok.geom.cell hx rfl he
  have hr := v.beforeCut_value (secondPoint C) em (!above) i a b q ok.geom.cell hy rfl he
  have h₀ : (v.what above).value i a b q =
        (if above then belowBoth else belowEither) (g i) q.1.1 x y := by
    cases above
    · simp only [what,Bool.false_eq_true,ite_false,Form.compl_val,Form.times_val]
      exact congrArg₂ (fun a b : ℤ => 1-(1-a)*(1-b)) hp hr
    · simp only [what,ite_true,Form.times_val]
      exact congrArg₂ (·*·) hp hr
  cases above <;> exact h₀

end RealT4.Circuit
