import RP.SF165.Rate.PairAction

namespace R65.Rate
open Cfg

/-! Beyond the checked widths, the common gain increases by C per crossing
and the correction cannot increase by more than K. -/
def WideDue (s : ℚ) (A : Body) (width owners : ℚ) (four : Bool) :=
  A.K + owners*K + extraCost s ≤
    w+(width-2)*C-s*A.v+(if four then r*A.v/3 else 0)+σ ∧
  A.N+(owners-1)*K+doc ≤ w+(width-2)*C-s*A.v+σ

theorem enlarge {s : ℚ} {A : Body} {x y : ℚ} {four : Bool}
    (hm : WideDue s A x y four) {u v : ℚ} (hx : x ≤ u) (hy : v-y ≤ u-x) :
    WideDue s A u v four := by
  have hc : K ≤ C := by decide +kernel
  have hk : 0 ≤ K := by decide +kernel
  have a := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hx)
  have b := mul_le_mul_of_nonneg_right hy hk
  exact ⟨by linarith only [hm.1,a,b],by linarith only [hm.2,a,b]⟩

namespace Paid
variable {k : Kind} {s f : ℚ} {miss : Bool} {z : Action}
variable (hz : Paid k s f miss z)
include hz

theorem wide_checked {width owners : ℚ} {four : Bool}
    (hk : Bill.large width owners four ∈ billsMixed)
    (hu : Bill.unkLarge width owners ∈ billsMixed) :
    WideDue s z.toBody width owners four := by
  have h := hz.has_mixed hk
  have h' := hz.has_mixed hu
  change -σ ≤ w+(width-2)*C-s*z.v+(if four then r*z.v/3 else 0)-z.K-owners*K-extraCost s at h
  change -σ ≤ w+(width-2)*C-s*z.v-z.N-(owners-1)*K-doc at h'
  exact ⟨by linarith only [h],by linarith only [h']⟩

theorem wide_four (owners : ℕ) (ho : owners ≤ 4) :
    WideDue s z.toBody 4 owners (decide (owners=4)) := by
  by_cases he : owners = 4
  · subst owners; rw [Nat.cast_ofNat]
    exact hz.wide_checked (by decide) (by decide)
  rw [decide_eq_false he]
  have h : WideDue s z.toBody 4 3 false := hz.wide_checked (by decide) (by decide)
  have ht : (owners:ℚ) ≤ 3 := by exact_mod_cast (show owners ≤ 3 by omega)
  exact enlarge h le_rfl (by linarith only [ht])

theorem wide_all (n j : ℕ) (hn : 5 ≤ n) (hj : j ≤ n) :
    WideDue s z.toBody n j false := by
  have h : WideDue s z.toBody 5 5 false := hz.wide_checked (by decide) (by decide)
  exact enlarge h (by exact_mod_cast hn) (sub_le_sub (by exact_mod_cast hj) le_rfl)

end Paid
end R65.Rate
