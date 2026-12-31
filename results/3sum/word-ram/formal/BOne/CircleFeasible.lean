import BOne.CirclePrice
import BOne.CircleHeight
import BOne.CircleBump

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Radial Word3
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  {a b c m r s t : ℝ} {σ ρ d : ℝ}
variable {M : Model K X} {A : Prices.Atlas K X}

def code (a b c r s t σ q : ℝ) := P a b c r s t - (1-σ)*(r+s+t) - σ*q

namespace Fan
variable (f : Fan T)

def OK (a b c : ℝ) := f.holds (sin a) (sin b) (sin c)

def Upper (A : Prices.Atlas K X) (m σ ρ : ℝ) :=
  ∀ a b c, Legal m a b c → f.OK a b c → ∀ r s t : ℝ,
    0 ≤ r → 0 ≤ s → 0 ≤ t →
    code a b c r s t σ (f.charge A r s t) ≤ ρ*(r+s+t)

theorem ok_cycle (hs : f.OK a b c) : f.cycle.OK b c a := f.rotate hs
theorem ok_swap (hs : f.OK a b c) : f.swap.OK a c b := f.reverse hs

theorem charge_eq (A : Prices.Atlas K X) (r s t : ℝ) :
    f.charge A r s t = rate T A ![T.scale r f.x,T.scale s f.y,T.scale t f.z] := by
  rw [←cost_marks]
  unfold charge
  congr 1
  ext w
  simp only [mem_marks,Finset.mem_insert,Finset.mem_singleton]
  simp [Fin.exists_fin_succ]

theorem charge_nonneg (A : Prices.Atlas K X) (r s t : ℝ) :
    0 ≤ f.charge A r s t := Diagonal.nonneg _ _

theorem without (A : Prices.Atlas K X) (h : CATZero X) (prices : Geom.AdmitsPrices K)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*Diagonal.cost A {T.vertex,T.scale s f.y,T.scale t f.z} = s+t+chord f.axial s t := by
  have hy : dist T.vertex f.y = 1 := f.cycle.len
  have hz : dist T.vertex f.z = 1 := f.cycle.cycle.len
  rw [Axis.pair h prices T A,length T hs,hy,dist_comm _ T.vertex,length T ht,hz,
    f.edge hs ht]
  ring

theorem edge_le (h : CATZero X) (A : Prices.Atlas K X) (hm : 0 < m)
    (hl : Legal m a b c) (w : f.OK a b c)
    (r : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    chord (cos a) s t ≤ f.charge A r s t := by
  have h1 := (chord_order (f.angle_order h hm hl w) hs ht).trans_eq (f.edge hs ht).symm
  rw [←Diagonal.pair A] at h1
  exact h1.trans (Diagonal.mono_cost _ (by simp [Finset.insert_subset_iff]))

theorem missing (h : CATZero X) (A : Prices.Atlas K X) (prices : Geom.AdmitsPrices K)
    (hm : 0 < m) (hl : Legal m a b c) (w : f.OK a b c)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P a b c r s t - f.charge A r s t ≤ r := by
  have he : 2*f.charge A r s t ≥ s+t+chord f.axial s t := by
    rw [←f.without A h prices hs ht]
    exact mul_le_mul_of_nonneg_left (Diagonal.mono_cost _ (by simp [Finset.insert_subset_iff]))
      (by norm_num)
  unfold P
  linarith only [he,chord_order (f.angle_order h hm hl w) hs ht,
    chord_max (cos_le_one b) ht hr,chord_max (cos_le_one c) hr hs]

variable {f}
theorem Upper.rotate (hu : f.Upper A m σ ρ) : f.cycle.Upper A m σ ρ := by
  intro a b c hl hw r s t hr hs ht
  have q := hu c a b hl.cycle.cycle (f.cycle.cycle.ok_cycle (f.cycle.ok_cycle hw)) t r s ht hr hs
  rw [f.price_rot]
  unfold code at q ⊢
  rw [P_cycle c a b t r s]
  rw [show r+s+t=t+r+s by ring]
  exact q
theorem Upper.swap (hu : f.Upper A m σ ρ) : f.swap.Upper A m σ ρ := by
  intro a b c hl hw r s t hr hs ht
  have q := hu a c b hl.swap (f.swap.ok_swap hw) r t s hr ht hs
  rw [f.price_rev]
  unfold code P at q ⊢
  rw [flip (cos a) t s,flip (cos c) s r,flip (cos b) r t] at q
  linarith only [q]
end Fan

end BOne.Circle
