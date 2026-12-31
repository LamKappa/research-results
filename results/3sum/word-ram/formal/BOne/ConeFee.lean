import BOne.ConeLattice

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Full fee response for an arbitrary finite list with a genuine
positive diagonal gain. The deleted sites and their price are computed
from the same placement and the same character. -/
open Rectangle Rectangle.Multi Press
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Infinite K]
  (T : ConeData X) (A : Prices.Atlas K X) (x : I → X) (p : I)

def baseMarks := (Filtration.old p).image (sites T.vertex x)

omit [Nonempty I] in
theorem base_mem {z : X} : z ∈ baseMarks T x p ↔
    z=T.vertex ∨ ∃ i, i ≠ p ∧ z=x i := by
  constructor
  · intro h
    obtain ⟨_ | i,hi,rfl⟩ := mem_image.mp h
    · exact .inl rfl
    exact .inr ⟨i,by simpa [Filtration.old] using hi,rfl⟩
  rintro (rfl|⟨i,hi,rfl⟩)
  · exact mem_image_of_mem _ (Filtration.has_output p)
  exact mem_image_of_mem (sites T.vertex x) (show some i ∈ Filtration.old p by
    simp [Filtration.old,hi])

def baseCost := Diagonal.cost A (baseMarks T x p)

omit [Infinite K] in
theorem shares :
    ∃ a, Share p (Profile.point A (sites T.vertex x)) a ∧
      baseCost T A x p = rate T A x*a := by
  let f := Profile.point A (sites T.vertex x)
  obtain ⟨a,_,_,ha⟩ := Filtration.old_price p f (Profile.point_mono A _)
  refine ⟨a,ha,?_⟩
  have h := Profile.price_eq A (sites T.vertex x) (Tensor.shared K (Filtration.old p) 2)
  rw [ha 2 (by decide),Nat.cast_ofNat,Real.log_rpow (by norm_num)] at h
  rw [baseCost,baseMarks,Diagonal.shared A (show (Filtration.old p).Nonempty from
    ⟨none,Filtration.has_output p⟩),rate]
  apply mul_left_cancel₀ (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  exact h.trans (by ring)

theorem fee (hom : Homogeneous T A) (disc : Disciplined A)
    (live : Live T x) (hp : 0 < baseCost T A x p) (hi : baseCost T A x p < rate T A x) :
    Fee (pressure T A x) p (rate T A x - baseCost T A x p) := by
  obtain ⟨a,ha,he⟩ := shares T A x p
  have hd := Live.pos T A x live
  rw [he] at hi hp
  have hlo : 0 < a := pos_of_mul_pos_right hp hd.le
  have hhi : a < 1 := (mul_lt_mul_iff_right₀ hd).mp (hi.trans_eq (mul_one _).symm)
  rw [he,show rate T A x - rate T A x*a = rate T A x*(1-a) by ring]
  exact Press.fee p (Profile.point_mono A _) hd hlo hhi ha (submodular T A x live hom disc)

end BOne.Radial
