import RP.SF167.TierPublic
import RP.SF167.Prices
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {a b : R → E} {m : R → ℚ}
    {lead : Finset V → Mask D}


/-- Four times the payable share, in the units of gross. On double crossings
only, the number of hits is necessarily zero, one or two. -/
def tripleFee (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (Z : R → Stamp V) (lead : Finset V → Mask D) (i : R) :=
  4*Tier.rate (∑ e ∈ F, if g.jump (Z i).cut e = 0 then 0 else g.hitWord P F s lead e)

omit [DecidableEq V] in
theorem triple_range (i : R) : 0 < g.tripleFee P F s Z lead i ∧
    g.tripleFee P F s Z lead i ≤ 4 :=
  ⟨mul_pos (by norm_num) (Tier.rate_bounds _).1,
    mul_le_of_le_one_right (by norm_num) (Tier.rate_bounds _).2⟩

omit [DecidableEq V] in
theorem amount_for {i : R} {x y : E} (h : g.Two P F (Z i).cut x y) :
    g.tripleFee P F s Z lead i = g.allowedShare P F s lead x y := by
  have hn : x ≠ y := fun he => h.distinct (congrArg _ he)
  have hs : ({x,y} : Finset E) ⊆ F := insert_subset h.left.1 (singleton_subset_iff.mpr h.right.1)
  rw [tripleFee,allowedShare,← sum_subset hs]
  · rw [sum_pair hn,ite_eq_right h.left.2,ite_eq_right h.right.2]
  intro e he hp
  obtain ⟨h1,h2⟩ : e≠x ∧ e≠y := by simpa using hp
  exact ite_eq_left (h.unique _ he h1 h2)

omit [DecidableEq V] in
theorem marked_rates {i : R} {x y : E} (h : g.Two P F (Z i).cut x y) :
    g.tripleFee P F s Z lead i / 4 =
      (if s x = lead (g.owner P F x) then
        (if s y = lead (g.owner P F y) then 1 else 1/3)
      else (if s y = lead (g.owner P F y) then 1/3 else 1/5)) := by
  rw [amount_for h,allowedShare]
  unfold hitWord
  split_ifs <;> norm_num [Tier.rate]

omit [DecidableEq V] in
theorem all_crossings :
    g.pricedPairs P F Z A (g.tripleFee P F s Z lead) = g.doubles P F Z A :=
  filter_true_of_mem (fun _ _ => triple_range _ |>.1)

variable [Fintype D] [Nonempty E]

theorem tagged_data (hf : g.Minimal P F) (hr : g.Routing P F s)
    (book : g.Funded P Z A) (lead : Finset V → Mask D) :
    let m := g.tripleFee P F s Z lead
    ∃ a b l r, g.MarkedRows P F s Z A (g.singles F Z A) (g.pricedPairs P F Z A m)
      a b m lead (g.twoAt P F Z A) l r := by
  intro m
  let T := g.pricedPairs P F Z A m
  have ex : ∀ j : R, ∃ a b, j ∈ T → g.Two P F (Z j).cut a b := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨a,b,h⟩ := (mem_filter.mp (mem_filter.mp hj).1).2
      exact ⟨a,b,fun _ => h⟩
    exact ⟨Classical.arbitrary _,Classical.arbitrary _,fun h => (hj h).elim⟩
  choose a b ha using ex
  have hp : g.TaggedPairs P F s Z T a b m lead :=
    ⟨fun _ h => (ha _ h).left,fun _ h => (ha _ h).right,fun _ h => (ha _ h).distinct,
      fun _ h => (amount_for (lead:=lead) (s:=s) (ha _ h)).le,
      fun _ h => (ha _ h).word_split hr (book.old _ (priced_sub h))⟩
  obtain ⟨l,r,hs,ht⟩ := sides_exist hf hr book
  exact ⟨a,b,l,r,book,filter_subset _ _,priced_sub,
    Disjoint.mono_right (filter_subset _ _) (g.disjoint_crossing _ _ _ _),
    fun _ hi => first_crossing book hr hi,hp,
    fun _ hi => (mem_filter.mp hi).2.le,fun _ => twoAt_sub,
    fun _ hj _ hi => not_single hf hr book hj hi,hs,ht⟩
end
end R67.Net
