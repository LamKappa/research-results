import RP.SF165.Supply.Reserve

/-! The two alternatives use one and the same actual protected
measurement. Only after each full inequality is established may their
weights be combined. -/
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

def offerMix (c : Scene g P F h Y T) (R : Finset D) (s : Mask D → ℚ)
    (b : ListOf D) (u v : ℚ) (i : Mask D) :=
  if live g P h s b i then min (u*G c R s i) (u*gapA c R i + v*gapU c R i) else 0

def mixedTime (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) (u v : ℚ) :=
  v*doubleDue c J R + ∑ i ∈ young c J, offerMix c R s b u v i

def onlyA (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) :=
  ∑ i ∈ young c J, if live g P h s b i then gapA c R i else 0

def gainBoth (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) :=
  ∑ i ∈ young c J, if live g P h s b i then
    (span c R i).dualTime (s i) (Pricing.fraction g P h i) else 0

section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D]

omit q₀ in
theorem pairTime_nn (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (R : Finset D) (Z : Finset E) (i : Mask D) (d : D) :
    0 ≤ pairTime g P F T J R Z i d := by
  unfold pairTime
  split
  · exact sum_nonneg fun r _ => by split <;> first | exact r.pos.le | exact le_rfl
  exact le_rfl

theorem mix_cell (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (Z : Finset E)
    (s : Mask D → ℚ) (b : ListOf D) {u v : ℚ} (hu : 0 ≤ u) (i : Mask D) :
    offerMix c R s b u v i ≤
      u*activeExtra c J R Z s b i+v*restingExtra c J R Z s b i := by
  by_cases hi : live g P h s b i
  · by_cases hx : availableAt g P F J R Z (b.packet i center)
    · simp only [offerMix,activeExtra,restingExtra,hi,hx,ite_true,not_true_eq_false,
        and_false,ite_false,mul_zero,add_zero]
      exact min_le_left ..
    simp only [offerMix,activeExtra,restingExtra,hi,hx,ite_true,true_and,ite_false,not_false_eq_true]
    exact (min_le_right ..).trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (pairTime_nn ..))) hu) le_rfl)
  simp [offerMix,activeExtra,restingExtra,hi]

theorem mix_compare (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (Z : Finset E)
    (s : Mask D → ℚ) (b : ListOf D) {u v : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {x y : ℚ}
    (hx : x+max (branch c J R Z s b true) (branch c J R Z s b false) ≤ y) :
    (u+v)*(x+singlesDue c J R) + mixedTime c J R s b u v ≤ (u+v)*y := by
  have h₁ := mul_le_mul_of_nonneg_left
    ((add_le_add le_rfl (le_max_left ..)).trans hx) hu
  have h₂ := mul_le_mul_of_nonneg_left
    ((add_le_add le_rfl (le_max_right ..)).trans hx) hv
  have h₃ := sum_le_sum (s:=young c J) fun i _ => mix_cell c J R Z s b (v:=v) hu i
  simp only [branch,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h₃
  unfold mixedTime
  linarith only [h₁,h₂,h₃]

theorem exact_time (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) :
    Cfg.β*raised c J R s b + Cfg.active*onlyA c J R s b +
      mixedTime c J R s b (Cfg.t-Cfg.active) (Cfg.o-Cfg.t) =
      (Cfg.o-Cfg.t)*doubleDue c J R+gainBoth c J R s b := by
  unfold raised onlyA mixedTime gainBoth
  rw [add_left_comm _ ((Cfg.o-Cfg.t)*doubleDue c J R),mul_sum,mul_sum,
    ←sum_add_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : live g P h s b i
  · simp only [offerMix,liftIf,hi,ite_true]
    rfl
  simp [offerMix,liftIf,hi]

end

namespace Ordinary
variable [Fintype E] [Nonempty V]
    {names : Finset V → Finset D} (u : Ordinary c s b names)
    {X : Type} [AddCommGroup X] [Module Bit X] {M : Mask D →ₗ[Bit] X}
include u

theorem weighted (hτ : 0 ≤ τ) (hd : Denied g P h s τ b .relay)
    (hp : c.pivot J ⊆ names J) (hb : B ⊆ c.pureWords J)
    (hM : Measurement.uses (names J) M) (hf : faithful M (rows id B))
    (w : Occ V E → ℚ) (hw : realOnly c J w)
    (hz : Held g (tree g P F J \ Measurement.core F c.paths M) T w) :
    (Cfg.o-Cfg.active)*(gross g P h s B+total (book g T) w+singlesDue c J (names J))+
      mixedTime c J (names J) s b (Cfg.t-Cfg.active) (Cfg.o-Cfg.t) ≤
      (Cfg.o-Cfg.active)*purse c J τ := by
  have he := u.meter hτ hd hp hb hM hf w hw hz
  have hx := mix_compare c J (names J) _ s b
    (show 0 ≤ Cfg.t-Cfg.active by norm_num [Cfg.t,Cfg.active])
    (show 0 ≤ Cfg.o-Cfg.t by norm_num [Cfg.o,Cfg.t]) he
  rw [show Cfg.t-Cfg.active+(Cfg.o-Cfg.t)=Cfg.o-Cfg.active by ring] at hx
  exact hx

end Ordinary
end
end R65.Supply.Pins
