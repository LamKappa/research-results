import RP.SF165.Supply.Gain

/-! The reserved-edge guarantee at the activation clock. The price test
needs the projection only on the claimed span. After pruning, its
no-annihilator criterion follows directly from that on the initial span.
The final order contains no auxiliary edges. -/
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

namespace Relay
variable (u : Relay c J s b R B L Z)
include u

theorem activate (h₀ : Rejects g P h Cfg.phys (awards g P h s τ) Grades.seats)
    (w : Occ V E → ℚ) (hw : Elsewhere c J w) (hz : Held g Z T w) :
    gross g P h s B + total (book g T) w + singlesDue c J R + onlyA c J R s b ≤
      g.bill (tree g P F J) + 400*Era.charge g P F T J (c.cap J) + B.card*τ/Cfg.phys := by
  obtain ⟨a⟩ := Activation.obtain_run u
  exact (le_of_eq (by abel : gross g P h s B + total (book g T) w + singlesDue c J R +
    onlyA c J R s b = gross g P h s B +
      (total (book g T) w + singlesDue c J R + onlyA c J R s b))).trans
        ((add_le_add le_rfl (a.accumulated w hw hz)).trans (a.funds h₀))

end Relay

namespace Ordinary
variable {names : Finset V → Finset D} (u : Ordinary c s b names)
    {X : Type} [AddCommGroup X] [Module Bit X] {M : Mask D →ₗ[Bit] X}
include u

theorem sparse (hτ : 0 ≤ τ)
    (h₀ : Rejects g P h Cfg.phys (awards g P h s τ) Grades.seats)
    (hp : c.pivot J ⊆ names J) (hb : B ⊆ c.pureWords J)
    (hM : Measurement.uses (names J) M) (hf : faithful M (rows id B))
    (w : Occ V E → ℚ) (hw : realOnly c J w)
    (hz : Held g (tree g P F J \ Measurement.core F c.paths M) T w) :
    gross g P h s B + total (book g T) w + singlesDue c J (names J) +
      onlyA c J (names J) s b ≤ purse c J τ := by
  obtain ⟨he,hh⟩ := true_cash hw hp hz
  have hq := u.reserved (hb.trans (filter_subset ..)) hM hf
  have hc := hq.activate h₀ _ he hh
  have h₁ := total.le (A:=book g T) (fun o _ => le_max_right 0 (w o))
  refine (add_le_add (add_le_add (add_le_add le_rfl h₁) le_rfl) le_rfl).trans (hc.trans ?_)
  apply le_trans _ (per_owner c J b s hτ hb)
  apply add_le_add
  · apply add_le_add
    · exact le_mul_of_one_le_left (g.bill_nn _) (le_add_of_nonneg_right (div_nonneg
        (mul_nonneg (by norm_num) Cfg.ε_pos.le) phys_pos.le))
    exact mul_le_mul_of_nonneg_right (by norm_num) (charge_nn c J)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_right ..)) hτ) phys_pos.le

end Ordinary
end
end R65.Supply.Pins
