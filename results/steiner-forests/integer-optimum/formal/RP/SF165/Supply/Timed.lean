import RP.SF165.Supply.OwnerTime

/-! A mixed row may be unknown globally but timely for this owner.
Such a record can spend unused real crossings at this owner, including
the completely idle comparison. -/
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

def timelyOnly (c : Scene g P F h Y T) (J : Finset V) (w : Occ V E → ℚ) :=
  ∀ o ∈ book g T, 0 < w o → J ∈ owners g P F (letter g o) ∧
    timely g P F T c.cap J (letter g o)

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem timely_cash {w : Occ V E → ℚ} (hw : timelyOnly c J w) (hp : c.pivot J ⊆ R)
    (h₀ : Held g (tree g P F J \ L) T w) :
    Elsewhere c J (fun o => max 0 (w o)) ∧
    Held g (shelter g P F T J R L) T (fun o => max 0 (w o)) := by
  constructor
  · intro o ho he
    have hx : foreign c J (letter g o) := he.elim pure_lost (fun h => h.1)
    exact max_eq_left (le_of_not_gt (fun h => hx.2 (hw _ ho h).2))
  intro o ho
  have hn : 0≤(weight g (shelter g P F T J R L) o:ℚ) := Nat.cast_nonneg _
  apply max_le hn
  by_cases hx : 0 < w o
  · obtain ⟨hj,hk⟩ := hw _ ho hx
    obtain ⟨d,hd,hm⟩ := (c.basis J).witness hj hk
    exact (h₀ _ ho).trans (Nat.cast_le.mpr (all_idle ho (fun h => hm (h.silent _ (hp hd)))))
  exact (le_of_not_gt hx).trans hn

namespace Ordinary
variable [Fintype E] [Nonempty V]
    {names : Finset V → Finset D} (u : Ordinary c s b names)
    {X : Type} [AddCommGroup X] [Module Bit X] {M : Mask D →ₗ[Bit] X}
include u

theorem timed (hτ : 0 ≤ τ)
    (h₀ : Rejects g P h Cfg.phys (awards g P h s τ) Grades.seats)
    (hd : Denied g P h s τ b .relay)
    (hp : c.pivot J ⊆ names J) (hb : B ⊆ c.pureWords J)
    (hM : Measurement.uses (names J) M) (hf : faithful M (rows id B))
    (w : Occ V E → ℚ) (hw : timelyOnly c J w)
    (hz : Held g (tree g P F J \ Measurement.core F c.paths M) T w)
    {t : ℚ} (hl : Cfg.active≤t) (hr : t≤Cfg.o) :
    t*(gross g P h s B+total (book g T) w)+later c J (names J) s b ≤
      wallet c J (names J) s b τ t := by
  obtain ⟨he,hh⟩ := timely_cash hw hp hz
  have hq := u.reserved (hb.trans (filter_subset ..)) hM hf
  have h₁ := total.le (A:=book g T) (fun o _ => le_max_right 0 (w o))
  have hc := hq.activate h₀ _ he hh
  have hd' := hq.joint hτ hd _ he hh
  apply aggregate_price c J _ _ _ _ hl hr
  · refine (add_le_add (add_le_add (add_le_add le_rfl h₁) le_rfl) le_rfl).trans (hc.trans ?_)
    apply le_trans _ (per_owner c J b s hτ hb)
    apply add_le_add
    · apply add_le_add
      · exact le_mul_of_one_le_left (g.bill_nn _) (le_add_of_nonneg_right (div_nonneg
          (mul_nonneg (by norm_num) Cfg.ε_pos.le) phys_pos.le))
      exact mul_le_mul_of_nonneg_right (by norm_num) (charge_nn c J)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right ..)) hτ) phys_pos.le
  have h₂ := (add_le_add (add_le_add le_rfl h₁) le_rfl).trans
    (hd'.trans (per_owner c J b s hτ hb))
  have hx := mix_compare c J (names J) _ s b
    (show 0 ≤ Cfg.t-Cfg.active by norm_num [Cfg.t,Cfg.active])
    (show 0 ≤ Cfg.o-Cfg.t by norm_num [Cfg.o,Cfg.t]) h₂
  rw [show Cfg.t-Cfg.active+(Cfg.o-Cfg.t)=Cfg.o-Cfg.active by ring] at hx
  exact hx

theorem idle (hτ : 0 ≤ τ)
    (h₀ : Rejects g P h Cfg.phys (awards g P h s τ) Grades.seats)
    (hd : Denied g P h s τ b .relay) (hp : c.pivot J ⊆ names J)
    (w : Occ V E → ℚ) (hw : timelyOnly c J w) (hz : Held g (tree g P F J) T w)
    {t : ℚ} (hl : Cfg.active≤t) (hr : t≤Cfg.o) :
    t*total (book g T) w+later c J (names J) s b ≤
      wallet c J (names J) s b τ t := by
  have hx := u.timed hτ h₀ hd hp (empty_subset _) (M:=(0 : Mask D →ₗ[Bit] Bit))
    (fun _ _ => rfl) (by simp [faithful]) w hw (by simpa [Measurement.core] using hz) hl hr
  simpa [gross] using hx

end Ordinary
end
end R65.Supply.Pins
