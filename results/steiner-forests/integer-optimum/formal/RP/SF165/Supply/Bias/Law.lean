import RP.SF165.Supply.Bias.Odds
import RP.SF165.Supply.Bias.Cuts

/-! A single finite rational law, with no condition on the physical
label at H, exposes every public pure and special mixed position used
to pay the inequalities. This law never enters the search algorithm. -/
namespace R65.Supply.Bias
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}


open Pins.Measurement (core uses)
open Rate.Graph (oneBit_bounds)
variable {f : Read D} {d₀ : D}

structure Distribution (N : Registers a) (J : Finset V) (p : Rate.Graph.Law (Read D)) : Prop where
  supported : p.Supports (fun f => uses (N.names J) f ∧ f (finalMask g P F T J)=1)
  basic : ∀ i ∈ otherBasic a J,
    p.avg (fun f => oneBit (f i))=1/2+tilt a J i
  secondary : ∀ o ∈ book g T,special a J o →
    p.avg (fun f => oneBit (f (letter g o)))≤3/4

theorem distribution (N : Registers a) (hh : Hold g P F h T J) :
    ∃ p, Distribution N J p := by
  let R := N.names J
  have hb := basic_head a hh
  obtain ⟨A,he,X,hX,dX,G,hc⟩ := public_code g P h R
  obtain ⟨e,hq⟩ := code_appearance he (basic_label hb) (active N hb)
  obtain ⟨p,hp,hm⟩ := realize hc (desired N he hc hq)
  let use (f : Read D) := f.comp (clip R)
  have hav {i : Mask D} (hi : i ∈ g.labels P h) (hc : clip R i≠0) :
      (p.map use).avg (fun f => oneBit (f i))=odds N J (clip R i) := by
    obtain ⟨j,hj⟩ := code_appearance he hi hc
    have hx := hm j
    rw [hj] at hx
    exact hx
  refine ⟨p.map use,?_,?_,?_⟩
  · intro i hi
    have h₁ := hp i hi
    rw [hq] at h₁
    exact ⟨Pins.Measurement.clipped R _,h₁⟩
  · intro i hi
    exact (hav (other_label hi) (active N (other.mp hi).2)).trans (odds_basic N hh hi)
  intro o ho hu
  exact (hav (Era.listed a.clock ho) (nonempty_special N hu)).trans_le
    (odds_bound N (distinct_special N hh hu)).2

end
end R65.Supply.Bias
