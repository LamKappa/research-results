import RealT4.PairCompiler

noncomputable section
namespace RealT4.Det
open RealT4.Board

abbrev Explore := (Pt × Pt) × Bool × ℝ
abbrev BQ := Explore × ℕ

def rangeScore (g : Grid) (a : Axis) (c x : Pt) (f : Bool) (t : ℝ) (y : Pt) :=
  if f then ray g a c x y (8*t) - ray g a c x y (2*t)
  else ray g a c y x (8*t) - ray g a c y x (2*t)

theorem range_iff (g : Grid) (a : Axis) (c x : Pt) (f : Bool) {t : ℝ}
    (ht : 0 ≤ t) (y : Pt) :
    rangeScore g a c x f t y = if bridge g a c x f t y then 1 else 0 := by
  have he := dist_symm g a c y x
  have ha : 2*t ≤ 8*t := by linarith
  cases f <;> simp only [rangeScore,ray,indicator,bridge_iff,beyond,sign,
    Bool.false_eq_true,ite_false,ite_true,neg_lt_neg_iff] <;>
    split_ifs <;> grind

theorem pool_eq (g : Grid) (a : Axis) (c x : Pt) (f : Bool) {t : ℝ}
    (ht : 0 ≤ t) (j : ℕ) :
    total (square (side g)) (fun p => rangeScore g a c x f t p * indicator (ordinal (side g) p < j)) =
    (upto (side g) (pool g a c x f t) j : ℤ) := by
  rw [upto,←total_flag,pool,filter_total]
  apply total_congr
  intro p _
  rw [range_iff _ _ _ _ _ ht p]
  cases bridge g a c x f t p <;> simp [indicator]

end RealT4.Det

namespace RealT4.Circuit
open RealT4.Machine RealT4.Det RealT4.Board
variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid}

def bProto (C : Context I X) : Field C BQ Explore := (Field.self C BQ).k1
def bSize (C : Context I X) := (Field.self C BQ).k2

def Dual.gapForm (v : Dual C g) : Predicate C ℕ BQ :=
  let q := bProto C
  let x := rowP C
  let y := rowK C
  let t := q.k2.k2
  let up := (v.rays x y t.eight).minus (v.rays x y t.twice)
  let dn := (v.rays y x t.eight).minus (v.rays y x t.twice)
  ((Form.pick q.k2.k1 up dn).times (v.prefix y (bSize C))).anchor q.k1.k1 q.k1.k2

theorem Dual.gap_total (v : Dual C g) (i : I) (q : BQ)
    (hc : fine (blocks (g i)) q.1.1.1) (hx : fine (side (g i)) q.1.1.2)
    (ht : 0 ≤ q.1.2.2) (hj : q.2 ≤ area (g i)) :
    (tally (rows (g i)) (rows (g i)) (v.gapForm.value i) q).toNat =
    Board.upto (side (g i)) (pool (g i) (v.delta.ref i) q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) q.2 := by
  rw [←Int.toNat_natCast (Board.upto _ _ _), ←pool_eq _ _ _ _ _ ht]
  apply congrArg Int.toNat
  unfold gapForm rows
  rw [Form.anchor_total _ _ _ _ _ _ _ hc hx]
  apply total_congr
  intro p hp
  let x := ((q.1.1.1.1,q.1.1.2.1),p.1)
  let y := ((q.1.1.1.2,q.1.1.2.2),p.2)
  let t := (bProto C).k2.k2
  have hy := square_mem.mp hp
  have h₁ := v.rays_value (rowP C) (rowK C) t.eight i x y q hc hx hy
  have h₂ := v.rays_value (rowP C) (rowK C) t.twice i x y q hc hx hy
  have h₃ := v.rays_value (rowK C) (rowP C) t.eight i x y q hc hy hx
  have h₄ := v.rays_value (rowK C) (rowP C) t.twice i x y q hc hy hx
  have he := v.prefix_val (rowK C) (bSize C) i x y q hy hj
  rw [Form.times_val,Form.pick_val]
  simp only [Form.minus_val]
  apply congrArg₂ (·*·) _ he
  exact congrArg₂ (fun a b : ℤ => if q.1.2.1 then a else b)
    (congrArg₂ (·-·) h₁ h₂) (congrArg₂ (·-·) h₃ h₄)

end RealT4.Circuit
