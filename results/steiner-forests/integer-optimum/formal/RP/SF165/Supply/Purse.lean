import RP.SF165.Supply.Compare
import RP.SF165.Supply.Measurement
import RP.SF167.Allowance

/-! The actual clock levels fit the fixed public capacity. Per-owner
fee conversions count the original distinct private signatures only.
This bound is common to the two ordinary modes and the relay mode. -/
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

open R67.Era.Season.Scene.Brief (exclusive pure_cap)
open R67.Era.Season (baseRank threshold rounds tiny)

def purse (c : Scene g P F h Y T) (J : Finset V) (τ : ℚ) :=
  expense c J τ 900 (exclusive g P F h J).card

section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D]

theorem capacityBound (c : Scene g P F h Y T)
    {n : ℕ} (hn : n < Grades.visits)
    (ha : baseRank=Grades.horizonAt (Grades.indexAt n)) (J : Finset V) :
    25*c.cap J ≤ Grades.seats := by
  have he : threshold rounds=Grades.cutoffAt (Grades.indexAt n) := by
    unfold threshold rounds Grades.cutoffAt
    rw [ha]
  exact (Nat.mul_le_mul_left 25 ((c.high J).trans_eq he)).trans (Grades.seats_bound hn).le

theorem private_bound (c : Scene g P F h Y T) (hb : B ⊆ c.pureWords J) (hS : S ⊆ young c J) :
    B.card+S.card ≤ (exclusive g P F h J).card := by
  have hd : Disjoint B S := disjoint_left.mpr fun _ hi hs =>
    (mem_filter.mp (hS hs)).2.2 (mem_filter.mp (hb hi)).2.1
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro i hi
  rcases mem_union.mp hi with h|h
  · have h₀ := mem_filter.mp (hb h)
    exact mem_filter.mpr ⟨h₀.1,h₀.2.2⟩
  have h₀ := mem_filter.mp (hS h)
  exact mem_filter.mpr ⟨h₀.1,h₀.2.1⟩

theorem per_owner (c : Scene g P F h Y T) (J : Finset V) (b : ListOf D)
    (s : Mask D → ℚ) (hτ : 0 ≤ τ) (hb : B ⊆ c.pureWords J) :
    expense c J τ 900 (B.card+(clients c J s b).card) ≤ purse c J τ := by
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (private_bound c hb (filter_subset ..))) hτ) phys_pos.le)

theorem charge_nn (c : Scene g P F h Y T) (J : Finset V) :
    0 ≤ Era.charge g P F T J (c.cap J) := by
  rw [←c.previous_sum]
  exact mul_nonneg (Nat.cast_nonneg _) (c.previous_nn _)

theorem capital_le (c : Scene g P F h Y T) (J : Finset V) (hτ : 0 ≤ τ) :
    capital c J τ ≤ purse c J τ := by
  have h₁ := private_bound c (J:=J) (B:=∅) (empty_subset _)
    (Subset.refl (young c J))
  rw [card_empty,zero_add] at h₁
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num) (charge_nn c J)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr h₁) hτ) phys_pos.le)

theorem purse_bound (c : Scene g P F h Y T) (hτ : 0≤τ) :
    (∑ J,purse c J τ) ≤
      (1+2*Cfg.ε/Cfg.phys+900*tiny)*g.bill F + (g.labels P h).card*τ/Cfg.phys := by
  have hn : (∑ J,((exclusive g P F h J).card:ℚ)) ≤ (g.labels P h).card := by
    exact_mod_cast pure_cap g P F h
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn hτ) phys_pos.le
  have hx := mul_le_mul_of_nonneg_left c.small (by norm_num : (0:ℚ)≤900)
  unfold Era.endBill at hx
  simp only [purse,expense,sum_add_distrib,←mul_sum,div_eq_mul_inv,←sum_mul,Era.exact_trees]
  unfold Cfg.phys at *
  linarith only [hx,hh]

end

variable [Fintype E]

omit [QCode V] [QCode E] in
theorem at_slot (hh : g.Progress P g.cost h) (hs : Stated g P h s)
    (d : D) (x : (spread hh d).Idx)
    (c : Scene g P F h Y T)
    (ha : baseRank=Grades.horizonAt (Grades.indexAt x.1.val))
    (names : Finset V → Finset D)
    (ho : ∀ J,∀ d ∈ names J,g.target P F d=J)
    (hn : ∀ J,(names J).card ≤ 25*c.cap J) :
    Ordinary c s (contents hh d x) names :=
  ⟨books hh hs d x,ho,hn,fun J => (hn J).trans (capacityBound c x.1.isLt ha J)⟩

end
end R65.Supply.Pins
