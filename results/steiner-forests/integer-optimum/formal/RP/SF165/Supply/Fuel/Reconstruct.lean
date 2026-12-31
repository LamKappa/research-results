import RP.SF165.Ledger.Firing
import RP.SF165.Supply.Bias.Cuts

/-! The real crossing labels over one owner sum to the corresponding
projection of the entire signature. The register distinguishes
algebraic counterparts even before either has a physical label. -/
namespace R65.Supply.Fuel
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask crossings)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed width_positive realUse)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special credit Charter Limits idleBit savedAt Diagram
  unitShadow shadow ash wide multiple raw luck sponsors leftover)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o o' : Occ V E} {d : D} {e e' : E}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}

    {c : Ledger.Card D} {N : Registers a} {sp ask : Finset (Mask D)}

section
omit [DecidableEq D]

theorem all_paths (a : Scene g P F h Y T) (ho : o ∈ book g T) :
    (∑ e ∈ crossings g F o,a.paths e) = letter g o := by
  let l := R67.Net.tag o.2
  have hp := Era.frozen a.clock (at_book.mp ho).1 (at_book.mp ho).2
  change _ = g.sig l
  rw [←g.routed_sum a.routing hp]
  unfold crossings R67.Net.crossingSet
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  rcases bit_cases (g.jump l e) with h|h
  · rw [h,zero_smul,ite_eq_right (not_not.mpr rfl)]
  rw [h,one_smul,ite_eq_left one_ne_zero]

theorem owner_paths (a : Scene g P F h Y T) (ho : o ∈ book g T) (J : Finset V) :
    (∑ e ∈ crossings g (tree g P F J) o,a.paths e) =
      g.isolate P F J (letter g o) := by
  rw [←all_paths a ho,map_sum]
  have h : crossings g (tree g P F J) o =
      (crossings g F o).filter fun e => g.owner P F e=J := by
    ext e
    simp only [crossings,R67.Net.crossingSet,tree,mem_filter]
    tauto
  rw [h,sum_filter]
  exact sum_congr rfl fun _ he => (g.isolate_row a.minimal a.routing (mem_filter.mp he).1 _).symm

theorem crossing_eq (ho : o ∈ book g T) (hi : letter g o ∈ a.pureWords J)
    (hw : weight g F o≤2) : crossings g (tree g P F J) o=crossings g F o :=
  eq_of_subset_of_card_le (filter_subset_filter _ tree_sub)
    (Pins.same_width a (at_book.mp ho).1 (at_book.mp ho).2 (mem_filter.mp hi).2.2 hw).symm.le

theorem singleton (ho : o ∈ book g T) (hi : letter g o ∈ a.pureWords J)
    (hw : weight g F o=1) :
    ∃ e ∈ F,crossings g (tree g P F J) o={e} ∧ a.paths e=letter g o := by
  obtain ⟨e,he⟩ := card_eq_one.mp hw
  change crossings g F o={e} at he
  have hx := all_paths a ho
  rw [he,sum_singleton] at hx
  exact ⟨e,(mem_filter.mp (show e ∈ crossings g F o from he.symm ▸ mem_singleton_self _)).1,
    (crossing_eq ho hi (hw.le.trans (by decide))).trans he,hx⟩

theorem two (ho : o ∈ book g T) (hi : letter g o ∈ a.pureWords J)
    (hw : weight g F o=2) :
    ∃ e ∈ F,∃ e' ∈ F,e≠e' ∧ crossings g (tree g P F J) o={e,e'} ∧
      crossings g F o={e,e'} ∧ a.paths e+a.paths e'=letter g o := by
  obtain ⟨e,e',hn,he⟩ := card_eq_two.mp hw
  change crossings g F o={e,e'} at he
  have hx := all_paths a ho
  rw [he,sum_pair hn] at hx
  have h₁ : e ∈ crossings g F o := by rw [he];simp
  have h₂ : e' ∈ crossings g F o := by rw [he];simp
  exact ⟨e,(mem_filter.mp h₁).1,e',(mem_filter.mp h₂).1,hn,
    (crossing_eq ho hi hw.le).trans he,he,hx⟩

theorem full_cut (hi : letter g o ∈ a.pureWords J) :
    Rebate.cut g P F h T a.paths o=1 := by
  have hn : o ∉ Era.allMixed g P F T := by
    intro hx
    have hc := Era.count_owners a.clock a.minimal hx
    change (owners g P F (letter g o)).card=weight g F o at hc
    rw [(mem_filter.mp hi).2.2,card_singleton] at hc
    have ht : 2≤weight g F o := (mem_filter.mp hx).2.1
    exact Nat.not_succ_le_self _ (ht.trans_eq hc.symm)
  exact ite_eq_right hn

theorem special_edge (ho : o ∈ book g T) (hs : special a J o) :
    ∃ e ∈ F,crossings g (tree g P F J) o={e} ∧
      a.paths e=g.isolate P F J (letter g o) := by
  obtain ⟨e,he⟩ := card_eq_one.mp (Bias.special_shape ho hs)
  change crossings g (tree g P F J) o={e} at he
  have hx := owner_paths a ho J
  rw [he,sum_singleton] at hx
  have h₁ : e ∈ crossings g (tree g P F J) o := he.symm ▸ mem_singleton_self _
  exact ⟨e,tree_sub (mem_filter.mp h₁).1,he,hx⟩

end
end
end R65.Supply.Fuel
