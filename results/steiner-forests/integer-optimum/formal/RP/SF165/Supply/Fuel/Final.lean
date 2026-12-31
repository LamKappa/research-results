import RP.SF165.Supply.Fuel.Head
import RP.SF165.Supply.Fuel.Private

/-! Per-occurrence expenditure for the actual registered comparison.
The charter branch uses one fixed card throughout, and each substituted
receipt is taken from the occurrence on which its full label was proved. -/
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

    {c : Ledger.Card D} {sp ask : Finset (Mask D)}

variable [Fintype E] [QCode V] [QCode E] [QCode D]
    (M : Round a Z b key L s₀ τ z)
include M

variable (N : Registers a) (hj : Hold g P F h T J) (hp : Fav g P F h T J)
    (hd : Diagram a (N.names J) L s₀ z J ask c)
include N hj hp hd

theorem firing : Ledger.Firing a (N.names J) s₀ z J c where
  special_bound _ ho hs := special_bound M N hj hd ho hs
  head _ ho := head M N hj hp hd ho
  positive _ hi _ ho := positive M N hj hp hd hi ho
  outer _ hi hx _ ho := outer M N hj hp hd hi hx ho
  single _ hi hx _ ho hw := single M N hj hi hx ho hw
  across _ hi _ hj' hij hx hy _ ho _ ho' hw hw' :=
    across M N hj hp hd hi hj' hij hx hy ho ho' hw hw'

end
end R65.Supply.Fuel
