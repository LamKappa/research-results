import RP.SF165.Supply.Weighted

/-! Owner expenditure at any legal amount of measured time.
The same row and the same measurement occur in both inequalities
before weighting. -/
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

def interim (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) :=
  mixedTime c J R s b (Cfg.t-Cfg.active) (Cfg.o-Cfg.t)

def later (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) :=
  (1-Cfg.Q)*singlesDue c J R + (Cfg.o-Cfg.t)*doubleDue c J R + gainBoth c J R s b

def wallet (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) (τ t : ℚ) :=
  Cfg.β*(singlesDue c J R+raised c J R s b) +
    (Cfg.o-t)*(singlesDue c J R+max (raised c J R s b) (doubleDue c J R)) +
    t*purse c J τ

omit q₀ in
theorem time_split {M x y A K t : ℚ}
    (hl : Cfg.active≤t) (hr : t≤Cfg.o)
    (ha : x+A≤y) (hk : (Cfg.o-Cfg.active)*x+K ≤ (Cfg.o-Cfg.active)*y)
    (hm : K ≤ (Cfg.o-Cfg.active)*M) :
    t*x+Cfg.active*A+K ≤ t*y+(Cfg.o-t)*M := by
  have he := mul_le_mul_of_nonneg_left ha (show 0≤Cfg.active by norm_num [Cfg.active])
  rcases le_total (x+M) y with h|h
  · have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hl)
    linarith only [he,hm,h₁]
  have h₂ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr)
  linarith only [he,hk,h₂]

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem interim_le (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (s : Mask D → ℚ)
    (b : ListOf D) :
    interim c J R s b ≤ (Cfg.o-Cfg.active)*max (raised c J R s b) (doubleDue c J R) := by
  have he : (∑ i ∈ young c J,offerMix c R s b (Cfg.t-Cfg.active) (Cfg.o-Cfg.t) i) ≤
      (Cfg.t-Cfg.active)*raised c J R s b := by
    rw [raised,mul_sum]
    apply sum_le_sum
    intro i _
    unfold offerMix liftIf
    split
    · exact min_le_left ..
    rw [mul_zero]
  set M := max (raised c J R s b) (doubleDue c J R)
  have h₁ := mul_le_mul_of_nonneg_left (show raised c J R s b ≤ M from le_max_left ..)
    (show 0 ≤ Cfg.t-Cfg.active by norm_num [Cfg.t,Cfg.active])
  have h₂ := mul_le_mul_of_nonneg_left (show doubleDue c J R ≤ M from le_max_right ..)
    (show 0 ≤ Cfg.o-Cfg.t by norm_num [Cfg.o,Cfg.t])
  unfold interim mixedTime
  linarith only [he,h₁,h₂]

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem aggregate_price (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) (τ : ℚ)
    {t v₀ : ℚ} (hl : Cfg.active≤t) (hr : t≤Cfg.o)
    (ha : v₀+singlesDue c J R+onlyA c J R s b ≤ purse c J τ)
    (hk : (Cfg.o-Cfg.active)*(v₀+singlesDue c J R)+interim c J R s b ≤
      (Cfg.o-Cfg.active)*purse c J τ) :
    t*v₀+later c J R s b ≤ wallet c J R s b τ t := by
  have h₀ := time_split hl hr ha hk (interim_le c J R s b)
  have he := exact_time c J R s b
  unfold later wallet
  unfold interim at h₀
  unfold Cfg.β at he ⊢
  linarith only [h₀,he]

end
end R65.Supply.Pins
