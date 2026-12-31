import RP.SF165.Supply.Bias.Cuts
import RP.SF165.Supply.Bias.Correction
import RP.SF165.Supply.Bias.Witness

/-! One complete payment by an actual readout. The price corrections
are disabled on the pinned row and are charged once on the original
unprojected label of each record. -/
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

def primary (g : Net V E D) (F : Finset E) (o : Occ V E) (u : Bit) :=
  result (weight g F o) u - (if 2 < weight g F o then 1 else 0)

def shared (a : Scene g P F h Y T) (J : Finset V) (o : Occ V E) (u : Bit) :=
  if special a J o then 1-oneBit u else 0

def bidAt (a : Scene g P F h Y T) (J : Finset V) (o : Occ V E) (u : Bit) :=
  if letter g o ∈ a.pureWords J then primary g F o u else shared a J o u

def bill (a : Scene g P F h Y T) (J : Finset V) (φ : Mask D → Bit) (o : Occ V E) :=
  bidAt a J o (φ (letter g o))

section
omit [DecidableEq D]

theorem lawful (a : Scene g P F h Y T) (J : Finset V) (f : Read D) :
    Pins.timelyOnly a J (bill a J f) := by
  intro o _ ho
  rw [bill,bidAt] at ho
  split at ho
  next hh =>
    obtain ⟨_,hb,he⟩ := mem_filter.mp hh
    have hj : J ∈ owners g P F (letter g o) := he.symm ▸ mem_singleton_self _
    exact ⟨hj,hb.1 _ hj⟩
  unfold shared at ho
  split at ho
  next hx => exact ⟨hx.2.1,hx.2.2.1 _ hx.2.1⟩
  exact (lt_irrefl _ ho).elim

theorem secured (N : Registers a) (hf : uses (N.names J) f) :
    Pins.Held g (tree g P F J \ core F a.paths f) T (bill a J f) := by
  intro o ho
  unfold bill bidAt
  split
  next hi => exact pure_free N hf ho hi
  unfold shared
  split
  next hs => exact mixed_free N hf ho hs
  exact Nat.cast_nonneg _

theorem sensitivity (a : Scene g P F h Y T) (J : Finset V) (o : Occ V E) (x y : Bit) :
    bidAt a J o x ≤ bidAt a J o y + 1 := by
  unfold bidAt
  split
  · unfold primary
    linarith only [(value_range (weight g F o) x).2,(value_range (weight g F o) y).1]
  unfold shared
  split
  · linarith only [(oneBit_bounds x).1,(oneBit_bounds y).2]
  norm_num

theorem adjustment (a : Scene g P F h Y T) (J : Finset V) (d₀ : D)
    (f : Read D) (o : Occ V E) :
    bill a J (wanted a J f) o ≤
      bill a J (changed a J d₀ f) o + totalLoss a J d₀ f (letter g o) := by
  unfold bill
  rcases paid_change a J d₀ f (letter g o) with he|he
  · rw [he];exact le_add_of_nonneg_right (loss_total_nn ..)
  exact (sensitivity ..).trans (add_le_add le_rfl he)

theorem adjusted (a : Scene g P F h Y T) (J : Finset V) (d₀ : D) (f : Read D) :
    total (book g T) (bill a J (wanted a J f)) - (∑ i ∈ otherBasic a J,expense a J f i) ≤
      total (book g T) (bill a J (changed a J d₀ f)) := by
  have hx := total.le (A:=book g T) fun o _ => adjustment a J d₀ f o
  rw [total.add,total.row a.clock (totalLoss a J d₀ f)] at hx
  exact sub_le_iff_le_add.mpr (hx.trans (add_le_add le_rfl (all_cost a J d₀ f)))

omit prec₀ in
theorem readable (hf : f H=1) : faithful f (rows id {H}) := by
  intro i hi he
  have hs : rows id {H}=one H := by
    change rows id (insert H ∅)=_
    rw [rows_insert,rows_empty,sup_bot_eq,id_eq]
  rw [hs] at hi
  rcases Binary.unique_span hi with h|rfl
  · exact h
  exact (one_ne_zero (hf.symm.trans he)).elim

end

variable [Fintype E] [Nonempty V] [QCode V] [QCode E] [QCode D]

theorem paid (M : Round a Z b key L s₀ τ z) (N : Registers a)
    (hj : Hold g P F h T J)
    (hs : uses (N.names J) f) (hf : f (finalMask g P F T J)=1) :
    let H := finalMask g P F T J
    s₀ H*g.publicTime P h H + total (book g T) (bill a J f) ≤
      Period.limitPrice a J (N.names J) s₀ L τ z := by
  have hx := Period.measured M N (singleton_subset_iff.mpr (basic_head a hj)) hs
    (readable hf) _ (lawful a J f) (secured N hs)
  simpa only [Pins.gross,sum_singleton] using hx

theorem certified (M : Round a Z b key L s₀ τ z) (N : Registers a)
    (hj : Hold g P F h T J) (hp : Fav g P F h T J)
    (hs : uses (N.names J) f) (hf : f (finalMask g P F T J)=1) :
    let H := finalMask g P F T J
    s₀ H*g.publicTime P h H +
      (total (book g T) (bill a J (wanted a J f)) - ∑ i ∈ otherBasic a J,expense a J f i) ≤
      Period.limitPrice a J (N.names J) s₀ L τ z := by
  let d₀ := L.packet 0 center
  exact (add_le_add le_rfl (adjusted a J d₀ f)).trans
    (paid M N hj (supported N hs d₀) (unchanged hj hp hf d₀))

end
end R65.Supply.Bias
