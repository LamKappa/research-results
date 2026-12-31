import RP.SF165.Supply.Sparse
import RP.SF165.Supply.Late

/-! C18 dual time for an arbitrary one-owner measurement. The amount
of owner exposure and all numbers in the two branches are fixed
before taking any weighted sum of measurements. -/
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

namespace Ordinary
variable [Fintype E] [Nonempty V]
    {names : Finset V → Finset D} (u : Ordinary c s b names)
    {X : Type} [AddCommGroup X] [Module Bit X] {M : Mask D →ₗ[Bit] X}
include u

theorem measured (hτ : 0 ≤ τ)
    (h₀ : Rejects g P h Cfg.phys (awards g P h s τ) Grades.seats)
    (hd : Denied g P h s τ b .relay)
    (hp : c.pivot J ⊆ names J) (hb : B ⊆ c.pureWords J)
    (hM : Measurement.uses (names J) M) (hf : faithful M (rows id B))
    (w : Occ V E → ℚ) (hw : realOnly c J w)
    (hz : Held g (tree g P F J \ Measurement.core F c.paths M) T w)
    {t : ℚ} (hl : Cfg.active≤t) (hr : t≤Cfg.o) :
    t*(gross g P h s B+total (book g T) w)+later c J (names J) s b ≤
      wallet c J (names J) s b τ t :=
  aggregate_price c J (names J) s b τ hl hr
    (u.sparse hτ h₀ hp hb hM hf w hw hz) (u.weighted hτ hd hp hb hM hf w hw hz)

theorem no_measurement (hτ : 0 ≤ τ)
    (h₀ : Rejects g P h Cfg.phys (awards g P h s τ) Grades.seats)
    (hd : Denied g P h s τ b .relay) (hp : c.pivot J ⊆ names J)
    (w : Occ V E → ℚ) (hw : realOnly c J w) (hz : Held g (tree g P F J) T w)
    {t : ℚ} (hl : Cfg.active≤t) (hr : t≤Cfg.o) :
    t*total (book g T) w+later c J (names J) s b ≤
      wallet c J (names J) s b τ t := by
  have hx := u.measured hτ h₀ hd hp (empty_subset _) (M:=(0 : Mask D →ₗ[Bit] Bit))
    (fun _ _ => rfl) (by simp [faithful]) w hw (by simpa [Measurement.core] using hz) hl hr
  simpa [gross] using hx

end Ordinary
end
end R65.Supply.Pins
