import RP.SF165.Supply.RelayFunds
import RP.SF165.Supply.Purse

/-! The actual untouched reserve determined by a fixed readout.
All remaining charges are passed to the same acquisition, even on
records involving an auxiliary seed. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R67.Era (count parent_part)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)

variable {a : Batch g P F h Y T s b full H}

variable {Z : Finset E} {go : Bool} {d₀ : D}

def shelter (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (R : Finset D) (L : Finset E) :=
  (tree g P F J \ L).filter fun e => ∃ o ∈ book g T,
    g.jump (tag o.2) e ≠ 0 ∧ ¬avoids g R o.2

section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D] [Fintype D] q₀

theorem shelter_in :
    shelter g P F T J R L ⊆ tree g P F J \ L := filter_subset ..

theorem shelter_valid : Witnessed g T R (shelter g P F T J R L) :=
  fun _ he => (mem_filter.mp he).2

theorem all_idle (ho : o ∈ book g T) (hi : ¬avoids g R o.2) :
    weight g (tree g P F J \ L) o ≤ weight g (shelter g P F T J R L) o := by
  apply card_le_card
  intro e he
  obtain ⟨he,hj⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,o,ho,hj,hi⟩,hj⟩

end

def realOnly (c : Scene g P F h Y T) (J : Finset V) (w : Occ V E → ℚ) :=
  ∀ o ∈ book g T, 0<w o → c.known (letter g o) ∧ J ∈ owners g P F (letter g o)

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem true_cash {w : Occ V E → ℚ}
    (hw : realOnly c J w) (hp : c.pivot J ⊆ R)
    (h₀ : Held g (tree g P F J \ L) T w) :
    Elsewhere c J (fun o => max 0 (w o)) ∧
    Held g (shelter g P F T J R L) T (fun o => max 0 (w o)) := by
  constructor
  · apply Elsewhere.known
    intro o ho hn
    exact max_eq_left (le_of_not_gt (fun h => hn (hw _ ho h).1))
  intro o ho
  have hn : 0≤(weight g (shelter g P F T J R L) o:ℚ) := Nat.cast_nonneg _
  apply max_le hn
  by_cases hx : 0 < w o
  · obtain ⟨hk,hj⟩ := hw _ ho hx
    obtain ⟨d,hd,hm⟩ := c.pivots hk hj
    exact (h₀ _ ho).trans (Nat.cast_le.mpr (all_idle ho (fun h => hm (h.silent _ (hp hd)))))
  exact (le_of_not_gt hx).trans hn

namespace Ordinary
variable {names : Finset V → Finset D} (u : Ordinary c s b names)
    {X : Type} [AddCommGroup X] [Module Bit X] {M : Mask D →ₗ[Bit] X}
include u

omit [QCode V] [QCode E] [QCode D] in
theorem reserved (hb : B ⊆ g.labels P h) (hM : Measurement.uses (names J) M)
    (hf : faithful M (rows id B)) :
    let D := Measurement.core F c.paths M
    Relay c J s b (names J) B D (shelter g P F T J (names J) D) := by
  intro K
  refine u.relay hb hM hf (shelter_in.trans sdiff_subset) ?_ shelter_valid
  intro e he
  have hx : e ∉ K := (mem_sdiff.mp (shelter_in he)).2
  by_contra h
  exact hx (mem_filter.mpr ⟨tree_sub (mem_sdiff.mp (shelter_in he)).1,h⟩)

variable [Fintype E] [Nonempty V]

theorem meter (hτ : 0 ≤ τ) (hd : Denied g P h s τ b .relay)
    (hp : c.pivot J ⊆ names J) (hb : B ⊆ c.pureWords J)
    (hM : Measurement.uses (names J) M) (hf : faithful M (rows id B))
    (w : Occ V E → ℚ) (hw : realOnly c J w)
    (hz : Held g (tree g P F J \ Measurement.core F c.paths M) T w) :
    let Z := shelter g P F T J (names J) (Measurement.core F c.paths M)
    gross g P h s B+total (book g T) w+
      max (branch c J (names J) Z s b true) (branch c J (names J) Z s b false) ≤
        purse c J τ := by
  intro Z
  obtain ⟨he,hh⟩ := true_cash hw hp hz
  have hq := u.reserved (hb.trans (filter_subset ..)) hM hf
  have hc := hq.joint hτ hd _ he hh
  exact (add_le_add (add_le_add le_rfl
    (total.le (fun o _ => le_max_right 0 (w o)))) le_rfl).trans
      (hc.trans (per_owner c J b s hτ hb))

end Ordinary
end
end R65.Supply.Pins
