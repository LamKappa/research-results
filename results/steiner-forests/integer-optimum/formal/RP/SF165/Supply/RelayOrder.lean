import RP.SF165.Supply.Seeds
import RP.SF165.Supply.Ordinary

/-! The auxiliary public query at the original pivot cutoff. Both
physical options use the same measured support, anchors, protected
edges and first-name choices. -/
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

namespace Relay
variable (u : Relay c J s b R B L Z)
include u

omit u [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem offer_ok (hi : i ∈ cohort c J s b R H Z go) : enter c R s i := by
  have he := in_candidate.mp (in_cohort.mp hi).1
  exact ⟨he.1.2.2,he.2.1⟩

omit [QCode V] [QCode E] [QCode D] in
theorem shelf_valid (go : Bool) :
    cohort c J s b R H Z go ⊆ (Kind.relay.view g P h b).enabled := by
  intro i hi
  obtain ⟨⟨hy,h₁,h₂,_⟩,_⟩ := in_candidate.mp (in_cohort.mp hi).1
  exact mem_filter.mpr ⟨h₁,(Pricing.preferred u.books.history (mem_filter.mp hy).1).mp h₂⟩

theorem supply (v : Seed c J s b R Z H) (go : Bool) :
    Plan g P h s (Kind.relay.view g P h b) false H (tree g P F J)
      (carried g P (tree g P F J \ Z) (g.important R))
      (carried g P L (g.important R)) (stars g P L R)
      (cohort c J s b R H Z go) (alter c R s false) (charge c R s false (cohort c J s b R H Z go)) := by
  have he := u.shelf_valid (H:=H) go
  have hb := u.books.view .relay
  refine ⟨hb,carried_into.trans sdiff_subset,carried_into.trans u.pathspace,?_,he,
    fun _ hi => (in_cohort.mp hi).2.2,fun _ _ h => alter_ok h,?_,?_⟩
  · intro x hx
    have ht := (star_inside g P L R x hx).1
    exact carry_walk ⟨_,ht,g.walk_self ..⟩ (star_valid hx)
  · intro i hi d hd
    have hx : d=b.packet i center := by
      rcases hd with h|h
      · obtain ⟨k,_,rfl⟩ := mem_image.mp h
        rfl
      exact (Bool.false_ne_true h.1).elim
    exact v.serve _ (mem_image.mpr ⟨_,(in_cohort.mp hi).1,hx.symm⟩)
  exact charge_ok c u.books.market (he.trans hb.law.listed) (fun _ hi _ => offer_ok hi)

def shipment (v : Seed c J s b R Z H) (go : Bool) := (u.supply v go).pack c.clock

theorem rule (v : Seed c J s b R Z H) (go : Bool) :
    Call c J R (u.shipment v go) := by
  apply (u.supply v go).call
  · exact fun _ hi => (mem_filter.mp (in_candidate.mp (in_cohort.mp hi).1).1.1).2
  · exact fun _ hi _ => offer_ok hi
  · exact fun _ _ _ _ => rfl
  · exact star_inside g P L R
  exact fun h => (Bool.false_ne_true h).elim

theorem confined (v : Seed c J s b R Z H) (go : Bool)
    (p : (u.shipment v go).State) (hs : I ⊆ (u.shipment v go).entries)
    (hh : (u.shipment v go).Consistent p I) : Confined c J R Z (u.shipment v go) p I :=
  ⟨⟨u.rule v go,hs,hh⟩,rfl,u.witness,
    ((u.supply v go).retained c.clock p hs).trans (union_subset (carried_mono u.trimmed) (Subset.refl _))⟩

omit u q₀ in
theorem sizing :
    rootCap Kind.relay.base=Grades.seats ∧ Kind.relay.setup.n=4*Grades.seats ∧
      0 < Kind.relay.setup.b := by
  have he := Ordinary.dimensions (4*Grades.seats)
  exact ⟨ite_eq_left rfl,he.1,(Grades.groups_pos (4*Grades.seats)).trans_eq he.2.symm⟩

theorem table (v : Seed c J s b R Z H) (go : Bool) :
    Group g P F h Y T s b .relay H R (remainder B H) {()}
      (fun _ => u.shipment v go) := by
  obtain ⟨hr,hn,hb⟩ := sizing
  have hs := u.fit.trans_eq hr.symm
  have h₁ : (stars g P L R).card ≤ 2*rootCap Kind.relay.base :=
    (star_size g P L R).trans (Nat.mul_le_mul_left 2 hs)
  have h₀ : (({()} : Finset Unit).biUnion fun _ => (u.shipment v go).base)=stars g P L R := by
    rw [singleton_biUnion]
    rfl
  refine ⟨(filter_subset ..).trans u.listed,hs,v.size.trans (Nat.mul_le_mul_left 2 hs),
    (congrArg Finset.card h₀).trans_le h₁,?_,?_,fun _ hi => (mem_filter.mp hi).2,?_,?_,?_,?_⟩
  · rw [h₀]
    exact ⟨v.disjoint u.books,star_inside g P L R,fun h => (Bool.false_ne_true h.symm).elim⟩
  · rw [h₀]
    exact (u.paid.sub (filter_subset ..)).star
  · rw [card_singleton]
    exact hb
  · exact fun i _ j _ ne => (ne (Subsingleton.elim i j)).elim
  · exact fun _ _ _ hi => (in_candidate.mp (in_cohort.mp hi).1).2.2.1
  intro _ _
  exact ((star_size g P L R).trans (Nat.mul_le_mul (by decide : 2≤4) u.fit)).trans_eq hn.symm

variable [Fintype E] [Nonempty V]

theorem transact (v : Seed c J s b R Z H) (go : Bool) (hτ : 0≤τ)
    (hd : Denied g P h s τ b .relay) :
    ∃ p : (u.shipment v go).State,∃ I : Finset (Mask D),
      Confined c J R Z (u.shipment v go) p I ∧
      gross g P h s B + (u.shipment v go).income p I ≤
        expense c J τ 600 (B.card+(clients c J s b).card) := by
  obtain ⟨p,I,hp,he⟩ := hd.original (u.table v go)
  have h₁ := hp () (mem_singleton_self ())
  have hx : I () ⊆ clients c J s b :=
    h₁.1.trans ((filter_subset ..).trans (filter_subset ..))
  have h₂ : (remainder B H).card ≤ B.card := card_le_card (filter_subset ..)
  have hcost := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add
    (Nat.cast_le (α:=ℚ) |>.mpr h₂) (Nat.cast_le (α:=ℚ) |>.mpr (card_le_card hx))) hτ) phys_pos.le
  have ha := u.announce v
  simp only [sum_singleton] at he
  refine ⟨p (),I (),u.confined v go _ h₁.1 h₁.2,?_⟩
  have hcar := (u.rule v go).owner
  rw [hcar] at he
  unfold gross expense at *
  rw [Nat.cast_add]
  apply (add_le_add ha le_rfl).trans
  rw [add_right_comm]
  apply (add_le_add he le_rfl).trans
  rw [add_right_comm]
  exact add_le_add le_rfl hcost

end Relay
end
end R65.Supply.Pins
