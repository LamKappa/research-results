import BOne.GainReach

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! The gain stops increasing once the other pivot mark takes over.
Its second difference then pays for a triangle adjacent to the endpoint. -/
def charge (f : ℝ → ℝ) (h v d : ℝ) := difference f h v (d*v) / v

def bend (f : ℝ → ℝ) (h v d : ℝ) := 2*charge f h v (d/2) - charge f h v d

def k (f : ℝ → ℝ) (h : ℝ) := (1+h)*(f (1+2*h)-f (1+h))

def g (f : ℝ → ℝ) (h : ℝ) := f (1+h)-f 1

variable {h v d l : ℝ} {f : ℝ → ℝ} (L : Leg f) (hh : 0 < h)
  (hv : v ∈ Ioo (0:ℝ) 1) (hd : 0 < d)
include L hh hv hd

theorem borders : 0 ≤ charge f h v d ∧ charge f h v d ≤ d*k f h := by
  have hv' := Ioo_subset_Icc_self hv
  have hw := mul_nonneg hd.le hv.1.le
  refine ⟨div_nonneg (L.nonneg hh hv' hw) hv.1.le,(div_le_iff₀ hv.1).mpr ?_⟩
  exact (L.next hh hv' hw).trans_eq (by unfold k;ring)

theorem bend_pos : 0 ≤ bend f h v d := by
  have hs := L.scale hh (Ioo_subset_Icc_self hv) (mul_nonneg hd.le hv.1.le)
    (show (1:ℝ)/2 ∈ Icc 0 1 by constructor <;>norm_num)
  rw [show 1/2*(d*v)=d/2*v by ring] at hs
  unfold bend charge
  rw [←mul_div_assoc,←sub_div]
  exact div_nonneg (by linarith only [hs]) hv.1.le

private theorem compare (hc : d*v ≥ 1-v) (hs : d*v ≤ 2*(1-v)) :
    ((1+d)*v-1)*g f h ≤
      2*difference f h v (d/2*v) - difference f h v (d*v) := by
  have h1 := sub_pos.mpr hv.2
  let t := d*v/(2*(1-v))
  have h0 : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (mul_nonneg hd.le hv.1.le) (by positivity),
    (div_le_one (by positivity)).mpr hs⟩
  have q := L.scale hh (Ioo_subset_Icc_self hv) h1.le h0
  have e : difference f h v (1-v) = difference f h v (d*v) := by
    rw [difference,difference,capped hh hv.2 le_rfl,capped hh hv.2 hc]
  rw [e,show t*(1-v)=d/2*v by unfold t;field_simp] at q
  have hg := mul_le_mul_of_nonneg_left (L.full hh hv hc) (sub_nonneg.mpr hc)
  apply le_of_mul_le_mul_left _ h1
  have he : (1-v)*t=d*v/2 := by unfold t;field_simp
  have hb := mul_le_mul_of_nonneg_left q h1.le
  rw [←mul_assoc,he] at hb
  unfold g
  linarith only [hb,hg]

theorem tent (hc : 1-v ≤ d*v) (hl : 0 ≤ l) (hg : l ≤ g f h) :
    min ((1+d)*v-1) (1-v)*l ≤ bend f h v d := by
  let w := min ((1+d)*v-1) (1-v)
  have hw : 0 ≤ w := le_min (by linarith) (sub_nonneg.mpr hv.2.le)
  have ht : w*l ≤ 2*difference f h v (d/2*v) - difference f h v (d*v) := by
    rcases le_total (d*v) (2*(1-v)) with hs|hs
    · refine le_trans ?_ (compare L hh hv hd hc hs)
      exact mul_le_mul (min_le_left _ _) hg hl (hw.trans (min_le_left _ _))
    have e : difference f h v (d/2*v) = difference f h v (d*v) := by
      rw [difference,difference,capped hh hv.2 (by linarith),capped hh hv.2 hc]
    rw [e,show ∀ x : ℝ, 2*x-x=x from fun _ => by ring]
    exact (mul_le_mul (min_le_right _ _) hg hl (sub_nonneg.mpr hv.2.le)).trans (L.full hh hv hc)
  unfold bend charge
  rw [←mul_div_assoc,←sub_div,le_div_iff₀ hv.1]
  exact (mul_le_of_le_one_right (mul_nonneg hw hl) hv.2.le).trans ht

end BOne.Gain
