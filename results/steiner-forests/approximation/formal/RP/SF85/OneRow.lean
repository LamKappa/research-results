import RP.SF85.CutRates
import RP.SF85.AllAges
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)


def missed (i : Mask D) : ℚ := if a.basic i ∧ i ∉ v.menu.enabled then 1 else 0
def discarded (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) : ℚ :=
  if i ∈ Badge.omitted g P h periods then 1 else 0

def cashAt (w : Family a) (r : Era V E) (U : Finset V) :=
  v.revenue v.rule (v.slots w v.rule) r U

theorem equivalent (w : Family a) (r : Era V E) (U : Finset V) :
    v.cashAt w r U =
    v.net r U + v.fund v.rule r U + v.entitled w v.rule (word g U)*s₀ (word g U) := rfl

theorem missed_nn (i : Mask D) : 0 ≤ v.missed i := by unfold missed;split <;> norm_num
omit tune [DecidableEq D] [Fintype E] in
theorem discarded_nn (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :
    0 ≤ discarded g P h i := by unfold discarded;split <;> norm_num

theorem idle_tau (he : (owners g P F i).card≠2) : v.tau i=0 := ite_eq_right he

theorem low_rebate (hi : i ∈ g.labels P h) (hl : V → Bit) (he : g.sig hl=i) :
    v.part i*firstPart g F hl+(v.part i-v.tau i)*splitFee a hl-v.tau i*offset g P h i ≤
    v.rebateAt hl := by
  have ht : 0 ≤ secondPart g P F hl := by unfold secondPart;split <;> norm_num
  have hn := mul_nonneg (v.tau_range hi).1 ht
  simp only [rebateAt,he]
  linarith only [hn]

theorem first_rate (hi : i ∈ g.labels P h) (hl : V → Bit) (he : g.sig hl=i)
    (hm : (owners g P F i).card≠2) :
    v.part i*firstPart g F hl+v.part i*splitFee a hl ≤ v.rebateAt hl := by
  simpa only [v.idle_tau hm,sub_zero,zero_mul] using v.low_rebate hi hl he

omit [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D] tune [DecidableEq D] [Fintype E] in
theorem one_part_nn (g : Net V E D) (F : Finset E) (l : V → Bit) :
    0 ≤ firstPart g F l := by unfold firstPart;split <;> norm_num

theorem slimBase {n : ℕ} (hn : n ≤ g.width F (Net.tag U)) (b : ℚ)
    (hb : b ≤ v.rebateAt (Net.tag U)) (r : Era V E) :
    (2*R85.u-p)*(n:ℚ)-2*R85.u + R85.J*b-s₀ (word g U)*v.part (word g U) ≤ v.net r U := by
  exact sub_le_sub (add_le_add
    (sub_le_sub (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
      (show 0≤2*R85.u-p by decide +kernel)) le_rfl) (mul_le_mul_of_nonneg_left hb J_pos.le)) le_rfl

theorem not_pair (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hm : (owners g P F (word g U)).card≠2) :
    0 ≤ v.rebateAt (Net.tag U) := by
  have ht := appears_public a.clock hr hu
  have hh : 0≤v.part (word g U) := (v.quote ht).1
  exact (add_nonneg (mul_nonneg hh (one_part_nn ..)) (mul_nonneg hh (split_nonneg ..))).trans
    (v.first_rate ht _ rfl hm)

theorem net_one (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hm : (owners g P F (word g U)).card=1) (hw : g.width F (Net.tag U)=1) :
    -p+(R85.J-s₀ (word g U))*v.part (word g U) ≤ v.net r U := by
  have ht := appears_public a.clock hr hu
  have hh : 0≤v.part (word g U) := (v.quote ht).1
  have hf := v.first_rate ht (Net.tag U) rfl (by omega)
  rw [firstPart,ite_eq_left (Net.onlyOne_iff.mpr hw),mul_one] at hf
  have hr' := (le_add_of_nonneg_right (mul_nonneg hh (split_nonneg a (Net.tag U)))).trans hf
  have hl := v.slimBase hw.ge _ hr' r
  rw [Nat.cast_one] at hl
  linarith only [hl]

theorem net_two (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hm : (owners g P F (word g U)).card≠2) (hw : 2≤g.width F (Net.tag U)) :
    W-s₀ (word g U)*v.part (word g U) ≤ v.net r U := by
  have h₀ := v.slimBase hw _ (v.not_pair hr hu hm) r
  rw [Nat.cast_ofNat,mul_zero,add_zero] at h₀
  exact le_trans (sub_le_sub (by decide +kernel) le_rfl) h₀

theorem net_three (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hm : (owners g P F (word g U)).card≠2) (hw : 3≤g.width F (Net.tag U)) :
    W+Rates.C-s₀ (word g U)*v.part (word g U) ≤ v.net r U := by
  have h₀ := v.slimBase hw _ (v.not_pair hr hu hm) r
  rw [Nat.cast_ofNat,mul_zero,add_zero] at h₀
  exact le_trans (sub_le_sub (by decide +kernel) le_rfl) h₀

end Board
end Scene
end Season
end Era
end
end R85
