import RP.SF165.Supply.Paths
import RP.SF167.OwnedScores
import RP.SF167.OptionalCost

/-! Every root or seed exception is bounded by the active block
containing a real endpoint. The time bound uses the one original
owner cutoff, shared by all the different trials. -/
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

section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D]

def exception (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (o : Occ V E) :=
  if c.cap J < count g P F o.1 J ∧ ¬avoids g R o.2 then (2:ℚ) else 0
def extra (c : Scene g P F h Y T) (J : Finset V) (R H : Finset D) (o : Occ V E) :=
  exception c J R o+exception c J H o

theorem exception_nn (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (o : Occ V E) :
    0 ≤ exception c J R o := by unfold exception;split <;> norm_num
theorem extra_nn (c : Scene g P F h Y T) (J : Finset V) (R H : Finset D) (o : Occ V E) :
    0 ≤ extra c J R H o := add_nonneg (exception_nn ..) (exception_nn ..)

theorem extra_pay (ho : o ∈ book g T) (ht : foreign c J (letter g o))
    (he : ¬(avoids g R o.2 ∧ avoids g H o.2)) :
    2 ≤ extra c J R H o := by
  by_cases hr : avoids g R o.2
  · have h₁ := exception_nn c J R o
    exact le_add_of_nonneg_of_le h₁ (ite_eq_left ⟨not_late ho ht,fun h => he ⟨hr,h⟩⟩).ge
  exact le_add_of_le_of_nonneg (ite_eq_left ⟨not_late ho ht,hr⟩).ge (exception_nn ..)

theorem time_cost (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (r : Era V E) :
    (∑ U ∈ g.active r.old, exception c J R ⟨r,U⟩ * r.len) ≤
      4*(R.card:ℚ)*(if c.cap J < count g P F r J then r.len else 0) := by
  let test (U : Finset V) := c.cap J < count g P F r J ∧ ¬avoids g R U
  let K := (g.active r.old).filter test
  have hs : K ⊆ (g.important R).image (g.block r.old) := by
    intro U hu
    obtain ⟨hu,_,he⟩ := mem_filter.mp hu
    unfold avoids at he
    push Not at he
    obtain ⟨x,hx,hx'⟩ := he
    exact mem_image.mpr ⟨x,hx,((g.eq_of_in_part (parent_part hu) x).mp hx').symm⟩
  have hv : K.card ≤ 2*R.card := (card_le_card hs).trans (card_image_le.trans (g.important_bound _))
  have hx : (K.card:ℚ) ≤ 2*(R.card:ℚ) := by exact_mod_cast hv
  change (∑ U ∈ g.active r.old,(if test U then (2:ℚ) else 0)*r.len) ≤ _
  rw [←sum_mul,←sum_filter,sum_const,nsmul_eq_mul]
  split
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by norm_num)) r.pos.le).trans_eq
      (by ring)
  next hn =>
    have he : K=∅ := eq_empty_of_forall_notMem (fun _ h => hn (mem_filter.mp h).2.1)
    simp [show (g.active r.old).filter test=∅ from he]

theorem end_cost (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) :
    total (book g T) (exception c J R) ≤ 4*(R.card:ℚ)*c.previous J := by
  rw [total.over]
  apply le_trans (sum_le_sum fun r _ => time_cost c J R r)
  rw [←mul_sum,Scene.previous,sum_filter]

theorem exceptional (c : Scene g P F h Y T) (J : Finset V) (R H : Finset D) :
    total (book g T) (extra c J R H) ≤ 4*((R.card:ℚ)+H.card)*c.previous J := by
  unfold extra
  rw [total.add]
  exact (add_le_add (end_cost c J R) (end_cost c J H)).trans_eq (by ring)

theorem local_exception (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (hR : R.card ≤ 25*c.cap J) :
    total (book g T) (extra c J R ∅) ≤ 100*Era.charge g P F T J (c.cap J) := by
  apply (exceptional c J R ∅).trans
  rw [←c.previous_sum,card_empty,Nat.cast_zero,add_zero,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [
    (show (R.card:ℚ)≤25*(c.cap J:ℚ) by exact_mod_cast hR)]) (c.previous_nn _)

theorem seed_exception (c : Scene g P F h Y T) (J : Finset V) (R H : Finset D)
    (hR : R.card ≤ 25*c.cap J) (hH : H.card ≤ 2*R.card) :
    total (book g T) (extra c J R H) ≤ 300*Era.charge g P F T J (c.cap J) := by
  apply (exceptional c J R H).trans
  rw [←c.previous_sum,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (c.previous_nn _)
  linarith only [(show (R.card:ℚ)≤25*(c.cap J:ℚ) by exact_mod_cast hR),
    (show (H.card:ℚ)≤2*(R.card:ℚ) by exact_mod_cast hH)]

theorem early_duration (hi : c.early i J) :
    g.publicTime P h i ≤ 2*c.previous J :=
  c.early_size (pure_lost hi).1 (pure_lost hi).2

end

end
end R65.Supply.Pins
