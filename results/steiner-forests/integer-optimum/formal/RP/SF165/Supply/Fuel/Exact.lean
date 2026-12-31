import RP.SF165.Ledger.Firing

/-! Recover the full original label of a projected head or a sponsor.
Both actual edges and both projected coordinates are tested. -/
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

theorem isolate_clip (N : Registers a) (J : Finset V) (i : Mask D) :
    clip (N.names J) (g.isolate P F J i)=clip (N.names J) i := by
  apply (clip_eq _).mpr
  intro d hd
  simp [R67.Net.isolate,N.owner J d hd]

theorem head_exact (N : Registers a) (hJ : Hold g P F h T J)
    (hi : i ∈ otherBasic a J) (he : e ∈ F) (he' : e' ∈ F)
    (hs : a.paths e + a.paths e'=i)
    (hx : clip (N.names J) (a.paths e)=clip (N.names J) (finalMask g P F T J)) :
    a.paths e=finalMask g P F T J := by
  let H := finalMask g P F T J
  have hv : a.paths e+a.paths e'=H+(H+i) := hs.trans (Rate.Graph.add_self_cancel ..).symm
  have hy := congrArg (clip (N.names J)) hv
  rw [map_add,map_add,hx] at hy
  have ht := (N.prepared J (Rebate.last a.clock hJ)).checks i
    (mem_erase.mp hi).2 (mem_erase.mp hi).1
  exact (ht.1 _ he _ he' hv ((clip_eq _).mp hx) ((clip_eq _).mp (add_left_cancel hy))).1

theorem sponsor_exact (N : Registers a) (hJ : Hold g P F h T J)
    (hi : i ∈ otherBasic a J) (he : e ∈ F) (he' : e' ∈ F)
    (hs : a.paths e + a.paths e'=finalMask g P F T J)
    (hx : clip (N.names J) (a.paths e)=clip (N.names J) i) :
    a.paths e=i := by
  let H := finalMask g P F T J
  have hv : a.paths e+a.paths e'=i+(H+i) :=
    hs.trans (by rw [add_comm H i,Rate.Graph.add_self_cancel])
  have hy := congrArg (clip (N.names J)) hv
  rw [map_add,map_add,hx] at hy
  have ht := (N.prepared J (Rebate.last a.clock hJ)).checks i
    (mem_erase.mp hi).2 (mem_erase.mp hi).1
  exact (ht.2 _ he _ he' hv ((clip_eq _).mp hx) ((clip_eq _).mp (add_left_cancel hy))).1

theorem apart (N : Registers a) (hJ : Hold g P F h T J)
    (hi : i ∈ otherBasic a J) :
    clip (N.names J) i≠clip (N.names J) (finalMask g P F T J) :=
  fun h => (mem_erase.mp hi).1 (Bias.comparable N (mem_erase.mp hi).2 (Bias.basic_head _ hJ) h)

end
end R65.Supply.Fuel
