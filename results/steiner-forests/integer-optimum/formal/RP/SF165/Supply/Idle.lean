import RP.SF165.Supply.Timed
import RP.SF165.Ledger.Phase

/-! Unit price for the measured clock. Its unused branch pays each
timely mixed participant even if another owner of that signature is
untimely. Each other protected trial has exactly the same unit limit. -/
namespace R65.Supply.Period
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene (Partition together)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)
open R65.Supply.Pins (Ordinary Credit Denied span fullDues capital purse gross)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j : Mask D} {I B S : Finset (Mask D)}
    {s : Mask D → ℚ} {τ v : ℚ} {b : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {Q : Partition V}
    {z : Mask D → Rate.Action} {O : Finset (Finset V)}

open R67.Era.Season.Scene.Brief (withinOwners switchable add_private incomeKnown)
open R67.Era.Season.Scene (bi_cost)
open R67.Era.Docket (Grouped)
variable {X : Finset (Finset V)} {b₀ : Mask D → ℚ} {W κ : Finset V → ℚ}

open Pins (firstDue singlesDue raised doubleDue later wallet gainBoth)
variable [Fintype E] [Nonempty V] [Nonempty D]
    {Z : Finset (TrialID V E)} {r : Finset V → D}
    {B₀ : Finset V → Stop.Crown V} {key : Mask D → D}
    {e : Finset V → ℚ}

open R67.Era.Season.Scene.Brief (mixed)
open Ledger (Round Registers stage activeTime passive)
open Pins (Held timelyOnly)
variable {M : Type} [AddCommGroup M] [Module Bit M]
    {f : Mask D →ₗ[Bit] M}

def limitPrice (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) (τ : ℚ) (z : Mask D → Rate.Action) :=
  (wallet c J R s b τ (activeTime c z J)-later c J R s b) / activeTime c z J

def freeOn (c : Scene g P F h Y T) (J : Finset V) (i : Mask D) :=
  mixed g P F i ∧ J ∈ owners g P F i ∧ timely g P F T c.cap J i

def vacant (c : Scene g P F h Y T) (J : Finset V) (o : Occ V E) : ℚ :=
  if freeOn c J (letter g o) then 1 else 0

section
omit [Nonempty V] [Nonempty D] [QCode V] [QCode E] [QCode D] [DecidableEq D] [Fintype E]

theorem vacant_timely (c : Scene g P F h Y T) (J : Finset V) :
    timelyOnly c J (vacant c J) := by
  intro o _ ho
  unfold vacant at ho
  split at ho
  next h => exact h.2
  exact (lt_irrefl _ ho).elim

theorem vacant_cost (c : Scene g P F h Y T) (J : Finset V) :
    Held g (tree g P F J) T (vacant c J) := by
  intro o ho
  unfold vacant
  split
  next hx =>
    obtain ⟨d,hd,hj⟩ := owner_iff.mp hx.2.1
    have hp := Era.frozen c.clock (at_book.mp ho).1 (at_book.mp ho).2
    obtain ⟨e,he,h₁⟩ := R67.Net.touched_by c.minimal hp hd
    obtain ⟨he,h₂⟩ := mem_filter.mp he
    exact Nat.one_le_cast.mpr (card_pos.mpr
      ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨he,h₁.symm.trans hj⟩,h₂⟩⟩)
  exact Nat.cast_nonneg _

theorem vacant_fee (c : Scene g P F h Y T) (J : Finset V) (z : Mask D → Rate.Action) :
    (stage c z J).x * total (book g T) (vacant c J) =
      ∑ i ∈ g.labels P h,passive c z J i*g.publicTime P h i := by
  unfold vacant
  rw [total.row c.clock (fun i => if freeOn c J i then 1 else 0),mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases he : freeOn c J i
  · rw [ite_eq_left he]
    unfold freeOn at he
    rw [passive,ite_eq_left he,one_mul]
  rw [ite_eq_right he]
  unfold freeOn at he
  rw [passive,ite_eq_right he,zero_mul,mul_zero]

end

section
omit [Nonempty D]
variable (u : Round c Z B₀ key b s τ z) (N : Registers c)
include u

omit [Nonempty V] in
theorem active_pos (J : Finset V) : 0 < activeTime c z J :=
  lt_of_lt_of_le (by norm_num [Cfg.active]) (u.bounds J).active_min

omit [Nonempty V] in
theorem income_limit (R : Finset D) {x : ℚ}
    (hx : activeTime c z J*x+later c J R s b ≤ wallet c J R s b τ (activeTime c z J)) :
    x ≤ limitPrice c J R s b τ z := by
  rw [limitPrice,le_div_iff₀ (active_pos u J),mul_comm]
  exact le_sub_iff_add_le.mpr hx

omit [Nonempty V] in
theorem limit_eq (J : Finset V) (R : Finset D) :
    activeTime c z J*limitPrice c J R s b τ z+later c J R s b =
    wallet c J R s b τ (activeTime c z J) := by
  rw [limitPrice,mul_div_cancel₀ _ (active_pos u J).ne',sub_add_cancel]

include N

theorem measured (hb : B ⊆ c.pureWords J) (hf : Pins.Measurement.uses (N.names J) f)
    (hF : faithful f (rows id B)) (w : Occ V E → ℚ) (hw : timelyOnly c J w)
    (hz : Held g (tree g P F J \ Pins.Measurement.core F c.paths f) T w) :
    gross g P h s B+total (book g T) w ≤ limitPrice c J (N.names J) s b τ z :=
  income_limit u _ ((Ledger.registered u.book N).timed u.book.fee u.book.smallOrder
    (u.book.material _) (N.sub J) hb hf hF w hw hz (u.bounds J).active_min (u.bounds J).total)

theorem idle (J : Finset V) (w : Occ V E → ℚ) (hw : timelyOnly c J w)
    (hz : Held g (tree g P F J) T w) :
    total (book g T) w ≤ limitPrice c J (N.names J) s b τ z :=
  income_limit u _ ((Ledger.registered u.book N).idle u.book.fee u.book.smallOrder
    (u.book.material _) (N.sub J) w hw hz (u.bounds J).active_min (u.bounds J).total)

theorem idle_portion (J : Finset V) :
    (∑ i ∈ g.labels P h,passive c z J i*g.publicTime P h i) ≤
      (stage c z J).x*limitPrice c J (N.names J) s b τ z := by
  rw [←vacant_fee]
  exact mul_le_mul_of_nonneg_left (idle u N J _ (vacant_timely c J) (vacant_cost c J)) (u.bounds J).x

theorem holder (J : Finset V) {v : ℚ}
    (hy : v ≤ (stage c z J).y*limitPrice c J (N.names J) s b τ z) :
    (∑ i ∈ g.labels P h,passive c z J i*g.publicTime P h i) + v +
      later c J (N.names J) s b ≤ wallet c J (N.names J) s b τ (activeTime c z J) := by
  have hp := add_le_add (idle_portion u N J) hy
  rw [←add_mul] at hp
  rw [←limit_eq u]
  exact add_le_add hp le_rfl

end
end
end R65.Supply.Period
