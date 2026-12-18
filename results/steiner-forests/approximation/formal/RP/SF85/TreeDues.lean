import RP.SF85.ClockSwitch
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


def extraPrice (v : Board a cfg s₀ τ) (r : Era V E) (J : Finset V) (i : Mask D) :=
  if kept g P F T J then
    if count g P F r J=2 then
      if v.selected J then Rates.R (v.charged i) else Rates.M (v.charged i)
    else if prior g P F T r J then
      if a.regular r J then
        if v.selected J then Rates.R (v.charged i) else Rates.U (v.charged i)
      else 0
    else if count g P F r J=3 then Rates.P (v.charged i) else 0
  else 0

def localDues (a : Scene g P F h Y T) (r : Era V E) (J : Finset V) :=
  if a.regular r J then seat g P F r J else 0

def anchorFee (J : Finset V) (i : Mask D) :=
  if i (v.anchor J) ≠ 0 then Rates.ω*p else 0

def paidPure (J : Finset V) (i : Mask D) :=
  if a.basic i then
    if v.selected J then
      if i=finalMask g P F T J then k
      else v.slimCash i-v.anchorFee J i
    else v.normalCash i
  else 0

def gift : Gifts V E := fun r U J =>
  let i := word g U
  if (owners g P F i).card=1 then v.paidPure J i
  else v.extraPrice r J i+localDues a r J

def whole (r : Era V E) (U : Finset V) :=
  ∑ J ∈ owners g P F (word g U),v.gift r U J
def surplus (J : Finset V) (r : Era V E) :=
  Season.resources g P F T a.scale a.shift v.gift r J
def entire (J : Finset V) := signedGift g P F T a.scale a.shift v.gift J

omit [DecidableEq D] [Fintype E] in
theorem base_due (a : Scene g P F h Y T) (r : Era V E) (J : Finset V) :
    0 ≤ localDues a r J := by unfold localDues;split;exact seat_nn ..;exact le_rfl

theorem fee_range (J : Finset V) (i : Mask D) :
    0 ≤ v.anchorFee J i ∧ v.anchorFee J i ≤ Rates.ω*p := by
  have ht := mul_nonneg Rates.ωpos.le p_pos.le
  unfold anchorFee;split <;> exact ⟨by first | exact ht | exact le_rfl,by first | exact ht | exact le_rfl⟩

theorem fee_ne (J : Finset V) (i : Mask D) (h : i (v.anchor J)=0) : v.anchorFee J i=0 :=
  ite_eq_right (not_not.mpr h)

theorem pure_nn (J : Finset V) (i : Mask D) : 0 ≤ v.paidPure J i := by
  unfold paidPure
  split
  next he =>
    have hi := a.visible he
    split
    · split
      · exact k_pos.le
      apply sub_nonneg.mpr
      exact (v.fee_range J i).2.trans ((show Rates.ω*p ≤ N₅ by decide +kernel).trans
        ((le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) Rates.γpos.le)
          (v.external_ok i).1)).trans (v.width_rate hi)))
    exact (half_pos k_pos).le.trans (v.high_cash hi)
  exact le_rfl

theorem types (v : Board a cfg s₀ τ) (i : Mask D) :
    0 ≤ Rates.P (v.charged i) ∧ 0 ≤ Rates.R (v.charged i) ∧
    Rates.P (v.charged i) ≤ Rates.U (v.charged i) ∧
    Rates.R (v.charged i) ≤ Rates.U (v.charged i) ∧
    Rates.U (v.charged i) ≤ Rates.M (v.charged i) := by
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) Rates.hpos.le) (v.external_ok i).1,
    mul_nonneg (mul_nonneg (by norm_num) Rates.γpos.le) (v.external_ok i).1,Rates.hierarchy _⟩

theorem extra_range (r : Era V E) (J : Finset V) (i : Mask D) :
    0 ≤ v.extraPrice r J i ∧ v.extraPrice r J i ≤ Rates.M (v.charged i) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := v.types i
  unfold extraPrice
  split_ifs <;> constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

theorem gift_nn (r : Era V E) (U J : Finset V) : 0 ≤ v.gift r U J := by
  simp only [gift]
  split
  · exact v.pure_nn ..
  exact add_nonneg (v.extra_range ..).1 (base_due ..)

theorem given_one (ho : owners g P F (word g U)={J}) (r : Era V E) :
    v.gift r U J=v.paidPure J (word g U) :=
  ite_eq_left (show (owners g P F (word g U)).card=1 by rw [ho,card_singleton])

theorem given_many (ho : (owners g P F (word g U)).card≠1) (r : Era V E) (J : Finset V) :
    v.gift r U J=v.extraPrice r J (word g U)+localDues a r J := ite_eq_right ho

end Board
end Scene
end Season
end Era
end
end R85
