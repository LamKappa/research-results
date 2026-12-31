import RP.SF165.Supply.Bias.Terms

/-! Parity of the *physical* support, using only original named routes.
Only one free crossing is collected per occurrence and a wide record
is discarded before the receipt is entered. -/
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


open R67.Era.Season.Scene.Brief (many_owners size_of_owners nc width_positive)
open Pins.Measurement (core uses)

abbrev Read (D : Type) := Mask D →ₗ[Bit] Bit
variable {f : Read D}

def free (a : Scene g P F h Y T) (J : Finset V) (f : Read D) (o : Occ V E) :=
  weight g (tree g P F J \ core F a.paths f) o

omit [DecidableEq D]
theorem routed (N : Registers a) (hf : uses (N.names J) f) (ho : o ∈ book g T) :
    f (letter g o)=∑ e ∈ g.crossingSet (tree g P F J) (R67.Net.tag o.2),f (a.paths e) := by
  let l := R67.Net.tag o.2
  have h₀ := at_book.mp ho
  have h₁ := Pins.Measurement.routing a.routing (Era.frozen a.clock h₀.1 h₀.2)
  change f (g.sig l)=_
  rw [h₁,map_sum]
  have hs : g.crossingSet (tree g P F J) l ⊆ F := (filter_subset ..).trans tree_sub
  rw [←sum_subset hs]
  · apply sum_congr rfl
    intro e he
    have hv : g.jump l e=1 := (bit_cases _).resolve_left (mem_filter.mp he).2
    rw [hv,one_smul]
  intro e he hn
  rw [map_smul]
  by_cases hz : g.jump l e=0
  · rw [hz,zero_smul]
  have ha : f (a.paths e)=0 := by
    apply hf
    intro d hd
    by_contra h
    have hj := (g.owned a.minimal a.routing he h).symm.trans (N.owner J d hd)
    exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨he,hj⟩,hz⟩)
  rw [ha,smul_zero]

theorem saved (N : Registers a) (hf : uses (N.names J) f) (ho : o ∈ book g T)
    (he : (weight g (tree g P F J) o : ℕ) • (1:Bit) ≠ f (letter g o)) :
    1≤free a J f o := by
  by_contra hn
  apply he
  rw [routed N hf ho]
  have hx (e) (hh : e ∈ g.crossingSet (tree g P F J) (R67.Net.tag o.2)) :
      f (a.paths e)=1 := by
    apply (bit_cases _).resolve_left
    intro hz
    have hm : e ∉ core F a.paths f := by simp [core,hz]
    exact hn (card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨(mem_filter.mp hh).1,hm⟩,(mem_filter.mp hh).2⟩⟩)
  rw [sum_congr rfl hx,sum_const]
  rfl

theorem special_shape (ho : o ∈ book g T) (hs : special a J o) :
    weight g (tree g P F J) o=1 := by
  have hx : 2≤ nc g P F o := hs.1
  exact many_owners a ho hs.1 hs.2.1 (le_antisymm (size_of_owners a ho)
    (hs.2.2.2.2.1.trans_le hx))

def result (n : ℕ) (u : Bit) : ℚ :=
  if n=1 then 1-oneBit u else oneBit u

omit prec₀ in
theorem value_range (n : ℕ) (u : Bit) : 0≤result n u ∧ result n u ≤ 1 := by
  unfold result oneBit
  split_ifs <;> norm_num

theorem pure_free (N : Registers a) (hf : uses (N.names J) f) (ho : o ∈ book g T)
    (hi : letter g o ∈ a.pureWords J) :
    result (weight g F o) (f (letter g o))-(if 2<weight g F o then 1 else 0) ≤
      (free a J f o:ℚ) := by
  have hn := Nat.cast_nonneg (α:=ℚ) (free a J f o)
  by_cases hw : 2<weight g F o
  · rw [ite_eq_left hw]
    exact (sub_nonpos.mpr (value_range ..).2).trans hn
  have h₁ := width_positive a ho
  have ht := at_book.mp ho
  have he := Pins.same_width a ht.1 ht.2 (mem_filter.mp hi).2.2 (le_of_not_gt hw)
  change weight g (tree g P F J) o = weight g F o at he
  rw [ite_eq_right hw,sub_zero]
  by_cases hq : (weight g (tree g P F J) o) • (1:Bit) = f (letter g o)
  · rw [←hq,he]
    have ha : weight g F o=1 ∨ weight g F o=2 := by omega
    rcases ha with ha|ha
    · rw [ha,one_smul,show result 1 1=0 from by simp [result,oneBit]];exact hn
    · rw [ha,show result 2 ((2:ℕ) • (1:Bit))=0 from by decide];exact hn
  exact (value_range ..).2.trans (Nat.one_le_cast.mpr (saved N hf ho hq))

theorem mixed_free (N : Registers a) (hf : uses (N.names J) f) (ho : o ∈ book g T)
    (hs : special a J o) :
    1-oneBit (f (letter g o)) ≤ (free a J f o:ℚ) := by
  rcases bit_cases (f (letter g o)) with he|he
  · have hn : weight g (tree g P F J) o • (1:Bit) ≠ f (letter g o) := by
      rw [special_shape ho hs,one_smul,he]
      exact one_ne_zero
    rw [he,show oneBit 0=0 by simp [oneBit],sub_zero]
    exact Nat.one_le_cast.mpr (saved N hf ho hn)
  rw [he,show oneBit 1=1 by simp [oneBit],sub_self]
  exact Nat.cast_nonneg _

end
end R65.Supply.Bias
