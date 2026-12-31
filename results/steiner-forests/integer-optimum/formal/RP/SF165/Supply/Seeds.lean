import RP.SF165.Supply.NoAnchor
import RP.SF165.Supply.Revenue
import RP.SF165.Supply.Stars

/-! One fixed, genuinely supported measurement and one fixed set of
protected edges. The connecting seed names are taken from eligible
priority signatures, not guessed as free unnamed auxiliary pairs. -/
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

structure Relay (c : Scene g P F h Y T) (J : Finset V)
    (s : Mask D → ℚ) (b : ListOf D) (R : Finset D) (B : Finset (Mask D))
    (L Z : Finset E) : Prop where
  books : Books g P h s b
  owner : ∀ d ∈ R,g.target P F d=J
  small : R.card ≤ 25*c.cap J
  fit : R.card ≤ Grades.seats
  listed : B ⊆ g.labels P h
  paid : Identifies g P L R B
  supported : L ⊆ support F c.paths R
  saved : Z ⊆ tree g P F J
  separate : Disjoint L Z
  witness : Witnessed g T R Z

def clients (c : Scene g P F h Y T) (J : Finset V) (s : Mask D → ℚ) (b : ListOf D) :=
  (young c J).filter (live g P h s b)

def readyFor (c : Scene g P F h Y T) (J : Finset V) (s : Mask D → ℚ) (b : ListOf D)
    (R : Finset D) (Z : Finset E) :=
  (clients c J s b).filter fun i =>
    0 < G c R s i ∧ silentOn R i ∧ availableAt g P F J R Z (b.packet i center)

def choicesFor (c : Scene g P F h Y T) (J : Finset V) (s : Mask D → ℚ) (b : ListOf D)
    (R : Finset D) (Z : Finset E) :=
  (readyFor c J s b R Z).image fun i => b.packet i center

def cohort (c : Scene g P F h Y T) (J : Finset V) (s : Mask D → ℚ) (b : ListOf D)
    (R H : Finset D) (Z : Finset E) (go : Bool) :=
  (readyFor c J s b R Z).filter fun i => go=true ∧ silentOn H i

def remainder (B : Finset (Mask D)) (H : Finset D) := B.filter (silentOn H)

structure Seed (c : Scene g P F h Y T) (J : Finset V)
    (s : Mask D → ℚ) (b : ListOf D) (R : Finset D)
    (Z : Finset E) (H : Finset D) : Prop where
  sub : H ⊆ choicesFor c J s b R Z
  size : H.card ≤ 2*R.card
  serve : ∀ d ∈ choicesFor c J s b R Z,
    (graph g P H).walk (material P (carried g P (tree g P F J \ Z) (g.important R)) H)
      (g.ask d).1 (g.ask d).2

theorem seeds (c : Scene g P F h Y T) (J : Finset V) (s : Mask D → ℚ) (b : ListOf D)
    (R : Finset D) (Z : Finset E) : ∃ H, Seed c J s b R Z H := by
  obtain ⟨H,hs,hm,ht⟩ := boosters g P (tree g P F J \ Z) (g.important R)
    (choicesFor c J s b R Z) (by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact (mem_filter.mp hi).2.2.2)
  exact ⟨H,hs,hm.trans (g.important_bound _),ht⟩

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem in_candidate :
    i ∈ readyFor c J s b R Z ↔
      (i ∈ young c J ∧ live g P h s b i) ∧
      0 < G c R s i ∧ silentOn R i ∧ availableAt g P F J R Z (b.packet i center) := by
  simp only [readyFor,clients,mem_filter]

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem in_cohort :
    i ∈ cohort c J s b R H Z go ↔ i ∈ readyFor c J s b R Z ∧ go=true ∧ silentOn H i :=
  mem_filter

namespace Seed
variable (u : Seed c J s b R Z H)
include u

theorem source (hd : d ∈ H) : ∃ i ∈ readyFor c J s b R Z,b.packet i center=d :=
  mem_image.mp (u.sub hd)

theorem disjoint (hb : Books g P h s b) : Disjoint R H := by
  apply disjoint_left.mpr
  intro d hd hh
  obtain ⟨i,hi,rfl⟩ := u.source hh
  obtain ⟨⟨_,he,_⟩,_,hw,_⟩ := in_candidate.mp hi
  exact hb.law.marks _ he center (hw _ hd)

theorem short (hb : Books g P h s b) (hd : d ∈ H) :
    g.death P h d ≤ 2*c.previous J := by
  obtain ⟨i,hi,rfl⟩ := u.source hd
  obtain ⟨⟨hy,he,hp,_⟩,_⟩ := in_candidate.mp hi
  rw [Pricing.priority,decide_eq_true_eq] at hp
  exact (R67.Net.after_user (hb.law.marks _ he center)).trans
    (hp.le.trans (early_duration (mem_filter.mp hy).2))

end Seed

namespace Relay
variable (u : Relay c J s b R B L Z)
include u

omit [QCode V] [QCode E] [QCode D] in
theorem pathspace : L ⊆ tree g P F J := u.supported.trans (roots_in c u.owner)

omit [QCode V] [QCode E] [QCode D] in
theorem trimmed : L ⊆ tree g P F J \ Z :=
  fun _ h => mem_sdiff.mpr ⟨u.pathspace h,disjoint_left.mp u.separate h⟩

theorem announce (hd : Seed c J s b R Z H) :
    gross g P h s B ≤ gross g P h s (remainder B H) +
      600*Era.charge g P F T J (c.cap J) := by
  let Q := remainder B H
  have hs : Q ⊆ B := filter_subset .. 
  let fee (d : D) (i : Mask D) := if i d≠0 then Cfg.R*g.publicTime P h i else 0
  have hn (d : D) (i : Mask D) : 0 ≤ fee d i := by
    unfold fee
    split
    · exact mul_nonneg (by norm_num [Cfg.R]) (g.public_nn ..)
    exact le_rfl
  have he (i) (hi : i ∈ B \ Q) :
      s i*g.publicTime P h i ≤ ∑ d ∈ H,fee d i := by
    obtain ⟨hi,hq⟩ := mem_sdiff.mp hi
    have h₀ : ¬silentOn H i := fun h => hq (mem_filter.mpr ⟨hi,h⟩)
    unfold silentOn at h₀
    push Not at h₀
    obtain ⟨d,h,h₀⟩ := h₀
    apply le_trans _ (single_le_sum (f:=fun d => fee d i) (fun d _ => hn d i) h)
    simp only [fee,ite_eq_left h₀]
    exact mul_le_mul_of_nonneg_right (u.books.market _ (u.listed hi)).2 (g.public_nn ..)
  have h₁ (d) (hh : d ∈ H) : (∑ i ∈ B \ Q,fee d i) ≤ 12*c.previous J := by
    refine (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans u.listed)
      (fun _ _ _ => hn d _)).trans ?_
    have h₀ := R67.Net.all_visits c.history d
    unfold R67.Net.mentions at h₀
    simp only [fee,←sum_filter,←mul_sum]
    rw [h₀]
    unfold Cfg.R
    linarith only [hd.short u.books hh,c.previous_nn J]
  have hot := sum_le_sum he
  rw [sum_comm] at hot
  have ht := hot.trans (sum_le_sum h₁)
  rw [sum_const,nsmul_eq_mul,←mul_assoc] at ht
  have h₂ : (H.card : ℚ) ≤ 50*c.cap J := by
    exact_mod_cast hd.size.trans ((Nat.mul_le_mul_left 2 u.small).trans_eq (by ring))
  have h₃ := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (by norm_num : (0:ℚ)≤12)) (c.previous_nn J))
  have h₄ := sum_sdiff (f:=fun i => s i*g.publicTime P h i) hs
  rw [←c.previous_sum]
  change gross g P h s B ≤ gross g P h s Q+_
  unfold gross
  linarith only [ht,h₃,h₄]

end Relay
end
end R65.Supply.Pins
