import RP.SF165.Supply.Fuel.Receipt
import RP.SF165.Supply.Fuel.Shadow

/-! The raw account at an occurrence. At width at least three,
the reservation alone supplies the full three amounts. -/
namespace R65.Supply.Fuel
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask crossings)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed width_positive realUse)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special credit Charter Limits idleBit savedAt Diagram
  unitShadow shadow ash wide multiple raw luck sponsors leftover)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o o' : Occ V E} {d : D} {e e' : E}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}

    {c : Ledger.Card D} {N : Registers a} {sp ask : Finset (Mask D)}

variable [Fintype E] [QCode V] [QCode E] [QCode D]
    (M : Round a Z b key L s₀ τ z)
include M

theorem reserve (J : Finset V) :
    let A := stage a z J
    A.U+A.ell+A.z ≤ leftover A-A.rest := by
  dsimp only [Rate.Plan.rest]
  linarith only [M.capacity J]

theorem raw_floor (R : Finset D) (J : Finset V) (c : Ledger.Card D) (o : Occ V E) :
    ash a R z J c o+credit a z o+Cfg.σ ≤ raw a R z J c o := by
  have hu := M.bounds J
  have he : 0 ≤ leftover (stage a z J)-(stage a z J).rest := by
    linarith only [hu.U,hu.ell,hu.z,reserve M J]
  have hw : 0 ≤ Ledger.wide g F o := by unfold Ledger.wide;split <;> norm_num
  dsimp only [raw]
  linarith only [mul_nonneg he hw]

theorem raw_above (R : Finset D) (J : Finset V) (c : Ledger.Card D) (o : Occ V E) :
    ash a R z J c o ≤ raw a R z J c o := by
  linarith only [raw_floor M R J c o,M.credit_positive o,sigma_nn]


variable (hd : Diagram a R L s₀ z J ask c)
include hd

theorem raw_nn (o : Occ V E) : 0 ≤ raw a R z J c o :=
  (ash_nn hd M o).trans (raw_above M R J c o)

theorem wide_floor (hw : 2 < weight g F o) :
    let A := stage a z J
    A.U+A.ell+A.z ≤ raw a R z J c o := by
  simp only [raw,Ledger.wide,ite_eq_left hw,mul_one]
  linarith only [reserve M J,ash_nn hd M o,M.credit_positive o,sigma_nn]

theorem luck_floor (hi : letter g o ∈ otherBasic a J) :
    let A := stage a z J
    raw a R z J c o-(A.U+A.ell)*(1+multiple g F o)/2 ≤ luck a R s₀ z J c o := by
  dsimp only [luck]
  apply le_add_of_nonneg_right
  split
  · exact le_rfl
  exact mul_nonneg (mul_nonneg (M.bounds J).z (rates hd _).2.2)
    (M.prices _ (Bias.other_label hi)).1

theorem multi_floor (hi : letter g o ∈ otherBasic a J) (hw : weight g F o ≠ 1) :
    raw a R z J c o-((stage a z J).U+(stage a z J).ell) ≤ luck a R s₀ z J c o := by
  have hx := luck_floor M hd hi
  simp only [multiple,ite_eq_right hw] at hx
  linarith only [hx]

omit M hd [Fintype E] [QCode V] [QCode E] [QCode D] in
theorem multi_row (hw : weight g F o ≠ 1) (hx : ¬c.inside (clip R (letter g o)))
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (a : Scene g P F h Y T) (J : Finset V) :
    let A := stage a z J
    luck a R s₀ z J c o = raw a R z J c o-(A.U+A.ell)+
      A.z*c.row (clip R (letter g o))*s₀ (letter g o) := by
  simp only [luck,multiple,ite_eq_right hw,ite_eq_right hx]
  ring

end
end R65.Supply.Fuel
