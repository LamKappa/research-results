import BOne.ConeNames

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! The actual shifted price supplies the entire trajectory, including
continuity at zero and the two marked pivot fees. -/
open Press Gain Filtration
variable {K X I : Type} [Field K] [Infinite K] [MetricSpace X] [Fintype I] [DecidableEq I]
  (T : ConeData X) (A : Prices.Atlas K X) (x : X) (y : I → X)
  (hom : Homogeneous T A) (disc : Disciplined A) (hx : dist T.vertex x=1)

include hom disc hx
theorem realize (a b : I → ℝ) (ha : Press.Pos a) (hb : Press.Pos b) :
    realized (sweep T A x y a b) := by
  intro h hh hg
  let z := long T x y a h
  have hz : Live T z := active T x y hx _ _
  have ht {d : ℝ} (hd : 0 ≤ d) := tag_pos ha hb hh hd
  let P d := diff T A z (tag a b h 0) (tag a b h d)
  refine ⟨P,fun _ _ => diff_zero _ _ _ _ _,
    fun d hd => diff_cont T A z hz (ht le_rfl) (ht hd.le),?_,?_⟩
  · intro d hd v hv
    have hd' := diff_deriv T A z hz hom (ht le_rfl) (ht hd.le) hv
    have e : (values T A z (shift (tag a b h 0) (offset v)) -
        values T A z (shift (tag a b h d) (offset v)))/v^2 =
        charge (sweep T A x y a b v) h v d := by
      have vp := hv.1
      unfold z
      rw [placed T A x y hom ha hb hh le_rfl hv,placed T A x y hom ha hb hh hd.le hv,
        zero_mul,Gain.zero hh (Set.Ioo_subset_Icc_self hv),charge,difference]
      field_simp
    rw [e] at hd'
    exact hd'
  intro d hd
  have hbase : 0 < baseCost T A z none := base_long T A x y hx _ _
  have gain : rate T A z - baseCost T A z none = g (sweep T A x y a b 0) h :=
    drop T A x y _ _ hh
  have fee' := fee T A z none hom disc hz hbase (sub_pos.mp (hg.trans_eq gain.symm))
  rw [gain] at fee'
  have same : Same none (tag a b h 0) (tag a b h d) := by
    rintro (_ | (_|i)) hi
    · exact False.elim (hi rfl)
    · rfl
    rfl
  have hi : tag a b h 0 none < tag a b h d none := by
    simp [tag,mul_pos hh hd]
  have cmp := fee' _ _ (ht le_rfl) (ht hd.le) same hi (1/2) (by constructor <;>norm_num)
  rw [tag_mid] at cmp
  refine log_bound hg ?_
  unfold P
  rw [at_one,at_one]
  exact cmp.trans_eq (by ring)

theorem inverse_square {a b : I → ℝ} (ha : Press.Pos a) (hb : Press.Pos b)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h0 : 1/r^2 ≤ slopeR (full T A x (feeSites T y a)) 1)
    (h1 : 1/s^2 ≤ slopeR (full T A x (feeSites T y b)) 1)
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    1/(mix r s v)^2 ≤ slopeR (full T A x (feeSites T y (blend a b v))) 1 := by
  have q := covered T A x y hx (realize T A x y hom disc hx) ha hb
  refine fill q hr hs ?_ ?_ v hv
  · rw [psi,sweep,show blend a b 0=a by ext;simp [blend]]
    exact h0
  rw [psi,sweep,show blend a b 1=b by ext;simp [blend]]
  exact h1

end BOne.Radial
