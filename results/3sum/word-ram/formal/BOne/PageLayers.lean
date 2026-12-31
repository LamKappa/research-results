import BOne.LiftSites

/-! One common set of layers for unmerged keys, aggregated prefixes
and signed terminal weights. Every target is returned at the correct
high cell. The number of layers is an input-independent constant. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9200
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Window.Page
open Word3 Side Finset
variable {κ p m k w U : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}
variable (r : Page T w U)

theorem pair (x y : r.Place) (g : r.F × r.C → r.F × r.C → ℤ) :
    (∑ i ∈ range (p^Size.order), ∑ j ∈ range (p^Size.order),
      (r.row lhs i x).2 * (r.row rhs j y).2 * g (r.row lhs i x).1 (r.row rhs j y).1) =
    ∑ a ∈ r.D.left, ∑ b ∈ r.D.right,
      if r.loc lhs a = x ∧ r.loc rhs b = y
      then r.f a * r.g b * g (r.ink lhs a) (r.ink rhs b) else 0 := by
  have b (i : ℕ) :
      (∑ j ∈ range (p^Size.order),
        (r.row lhs i x).2 * (r.row rhs j y).2 * g (r.row lhs i x).1 (r.row rhs j y).1) =
      ∑ a ∈ r.D.right, if r.loc rhs a = y
        then (r.row lhs i x).2 * r.g a * g (r.row lhs i x).1 (r.ink rhs a) else 0 := by
    have h := r.total rhs y (g (r.row lhs i x).1)
    have f := congrArg (fun t => (r.row lhs i x).2 * t) h
    simpa only [mul_sum,mul_ite,mul_zero,←mul_assoc,Side.keysOf,Side.massAt] using f
  simp_rw [b]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : r.loc rhs a = y
  · have e := r.total lhs x (fun t => r.g a * g t (r.ink rhs a))
    simpa only [h,ite_true,and_true,mul_assoc,Side.keysOf,Side.massAt] using e
  · simp [h]

def layer (i j t : ℕ) : Seven.Data p m r.depth where
  F x := (r.row lhs i x).1
  G x := (r.row rhs j x).1
  D x := (r.row dst t x).1
  A x := (r.row lhs i x).2
  B x := (r.row rhs j x).2

def query (z : ℤ) (u : Rank.Dig p r.a) := r.maps.scanY (r.P.full (r.D.z z)) u
def evaluate (A : Size.Engine p m r.depth) (z : ℤ) (u : Rank.Dig p r.a) :=
  ∑ i ∈ range (p^Size.order), ∑ j ∈ range (p^Size.order),
    A (r.layer i j (r.dest z)) (r.loc dst z) (r.query z u)

theorem answer {A : Size.Engine p m r.depth} (he : Size.Exact A)
    (z : ℤ) (hz : z ∈ r.D.target) (u : Rank.Dig p r.a) :
    r.evaluate A z u = r.D.weighted r.P z u r.f r.g := by
  let y := r.query z u
  let k := r.loc dst z
  let g := fun a b : r.F × r.C => if a+b = r.ink dst z then (1:ℤ) else 0
  have eq : r.evaluate A z u = ∑ t : r.E,
      ∑ a ∈ r.D.left, ∑ b ∈ r.D.right,
        if r.loc lhs a = k-(y,t) ∧ r.loc rhs b = (y,t)
        then r.f a*r.g b*g (r.ink lhs a) (r.ink rhs b) else 0 := by
    simp_rw [← r.pair _ _ g]
    rw [sum_comm (s:=univ (α:=r.E))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=univ (α:=r.E))]
    refine sum_congr rfl fun j _ => ?_
    rw [he]
    simp only [Cells.raw,layer,k,y,r.target z hz,g,mul_ite,mul_one,mul_zero]
  rw [eq,sum_comm]
  refine Eq.trans ?_ (Preview.kept_sum r.D r.P z u r.f r.g).symm
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single (r.loc rhs b).2]
  · have ha : (r.P.full (r.D.x a)).1 = u ∧
        r.P.full (r.D.x a)+r.P.full (r.D.y b) = r.P.full (r.D.z z) ↔
        r.loc lhs a + r.loc rhs b = k ∧ (r.loc rhs b).1 = y ∧
          r.ink lhs a + r.ink rhs b = r.ink dst z :=
      (r.maps.gate _ _ _ _).symm
    by_cases hv : (r.loc rhs b).1 = y
    · simp only [ha]
      simp [←hv,eq_sub_iff_add_eq,g,ite_and]
    · have h₀ : r.loc rhs b ≠ (y,(r.loc rhs b).2) := fun e => hv (congrArg Prod.fst e)
      simp [ha,h₀,hv]
  · intro t ht
    exact ite_eq_right fun hh => ht (congrArg Prod.snd hh.2).symm

end BOne.Window.Page
