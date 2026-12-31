import RP.SF165.Supply.Bias.Terms
import RP.SF165.Rate.Graph.Base

/-! The bias is chosen independently for each complete public pair.
Rows without a second basic row are given the unbiased marginal. -/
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


open Rate.Graph (bits_add)
def shift (x y : ℚ) : ℚ := if x < y then -1/4 else if y < x then 1/4 else 0

omit prec₀ in
theorem shift_limit (x y : ℚ) : -1/4 ≤ shift x y ∧ shift x y ≤ 1/4 := by
  unfold shift;split_ifs <;> norm_num

omit prec₀ in
theorem shift_swap (x y : ℚ) : shift y x= -shift x y := by
  unfold shift;split_ifs <;> linarith

omit prec₀ in
theorem shifted (x y : ℚ) : shift x y*x + shift y x*y=|x-y|/4 := by
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_of_neg (sub_neg.mpr h)]
    simp only [shift,h,not_lt.mpr h.le,ite_true,ite_false]
    ring
  · rw [h,sub_self,abs_zero];simp [shift]
  rw [abs_of_pos (sub_pos.mpr h)]
  simp only [shift,h,not_lt.mpr h.le,ite_true,ite_false]
  ring

def twin (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (i : Mask D) := i+finalMask g P F T J

def pairs (a : Scene g P F h Y T) (J : Finset V) :=
  (otherBasic a J).filter fun i => twin g P F T J i ∈ otherBasic a J

def tilt (a : Scene g P F h Y T) (J : Finset V) (i : Mask D) :=
  if i ∈ pairs a J then
    shift (face g P F h T i) (face g P F h T (twin g P F T J i))
  else 0

section
omit [DecidableEq D]

omit prec₀ in
theorem involution (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (i : Mask D) : twin g P F T J (twin g P F T J i)=i := by
  simp only [twin,add_assoc,bits_add,add_zero]

theorem partners (hi : i ∈ pairs a J) : twin g P F T J i ∈ pairs a J :=
  mem_filter.mpr ⟨(mem_filter.mp hi).2,by rw [involution];exact (mem_filter.mp hi).1⟩

theorem tilt_limit (a : Scene g P F h Y T) (J : Finset V) (i : Mask D) :
    -1/4≤tilt a J i ∧ tilt a J i≤1/4 := by
  unfold tilt
  split
  · exact shift_limit ..
  norm_num

theorem opposite_tilt (hi : i ∈ pairs a J) :
    tilt a J (twin g P F T J i)= -tilt a J i := by
  rw [tilt,ite_eq_left (partners hi),tilt,ite_eq_left hi,involution,shift_swap]

theorem sum_tilt (a : Scene g P F h Y T) (J : Finset V) :
    (∑ i ∈ otherBasic a J,tilt a J i*face g P F h T i)=skewSum a J/8 := by
  let r := twin g P F T J
  let m := face g P F h T
  let cost := fun i => tilt a J i*m i
  have h₀ : (∑ i ∈ pairs a J,cost i)=(∑ i ∈ otherBasic a J,cost i) := by
    exact sum_subset (filter_subset ..) (fun i _ hi => by simp [cost,tilt,hi])
  have h₁ : (∑ i ∈ pairs a J, cost (r i))=(∑ i ∈ pairs a J,cost i) := by
    apply sum_bij (fun i _ => r i)
    · exact fun _ hi => partners hi
    · intro i _ j _ h
      exact (involution g P F T J i).symm.trans
        ((congrArg r h).trans (involution g P F T J j))
    · exact fun i hi => ⟨r i,partners hi,involution ..⟩
    exact fun _ _ => rfl
  have hs (i) (hi : i ∈ pairs a J) :
      cost i + cost (r i) = (1/4)*|m i-m (r i)| := by
    unfold cost r
    rw [tilt,ite_eq_left hi,tilt,ite_eq_left (partners hi),involution]
    exact (shifted (m i) (m (twin g P F T J i))).trans (by ring)
  have ht := sum_congr rfl hs
  rw [sum_add_distrib,h₁,h₀,←mul_sum] at ht
  have h₂ : (∑ i ∈ pairs a J,|m i-m (r i)|) = skewSum a J := by
    rw [pairs,sum_filter]
    rfl
  change (∑ i ∈ otherBasic a J,cost i)=_
  linarith only [ht,h₂]

end
end
end R65.Supply.Bias
