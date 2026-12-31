import RP.SF165.Supply.Call
import RP.SF165.Supply.Physical

/-! Simultaneous full-list and priority-list comparisons on any group
of distinct original owners. A row may be offered only once. The base
tasks are the real pivot pairs and are routed solely on the pivot paths. -/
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

variable {K : Finset V} {k : Kind} {O : Finset (Finset V)}
    {names : Finset V → Finset D}

structure Ordinary (c : Scene g P F h Y T) (s : Mask D → ℚ) (b : ListOf D)
    (names : Finset V → Finset D) : Prop where
  books : Books g P h s b
  owner : ∀ J,∀ d ∈ names J,g.target P F d=J
  small : ∀ J,(names J).card ≤ 25*c.cap J
  fit : ∀ J,(names J).card ≤ Grades.seats

def advertised (c : Scene g P F h Y T) (s : Mask D → ℚ) (b : ListOf D)
    (names : Finset V → Finset D) (k : Kind)
    (take : Finset V → Mask D → Prop) (J : Finset V) :=
  (young c J).filter fun i =>
    i ∈ b.enabled ∧ take J i ∧ (k.all=false → enter c (names J) s i) ∧ silentOn (names J) i

namespace Ordinary
variable (u : Ordinary c s b names) (k : Kind) (take : Finset V → Mask D → Prop)
include u

omit [QCode V] [QCode E] [QCode D] in
theorem shelf_valid (J : Finset V) :
    advertised c s b names k take J ⊆ (k.view g P h b).enabled := by
  intro i hi
  obtain ⟨h₁,h₂,_,hv,_⟩ := mem_filter.mp hi
  unfold Kind.view
  split
  · exact h₂
  next hx =>
    exact mem_filter.mpr ⟨h₂,(Pricing.preferred u.books.history (mem_filter.mp h₁).1).mp
      (hv (Bool.eq_false_iff.mpr hx)).1.1⟩

theorem stem (J : Finset V) :
    Plan g P h s (k.view g P h b) k.all ∅ (tree g P F J)
      (tree g P F J) (support F c.paths (names J)) ((names J).image g.ask)
      (advertised c s b names k take J) (alter c (names J) s k.all)
      (charge c (names J) s k.all (advertised c s b names k take J)) := by
  have hs := u.shelf_valid k take J
  have hb := u.books.view k
  refine ⟨hb,Subset.refl _,roots_in c (u.owner J),?_,hs,?_,fun _ _ ha => alter_ok ha,?_,?_⟩
  · intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact Era.connected c.routing hd
  · intro i _ d hd
    exact (notMem_empty d hd).elim
  · intro i hi d hd
    have hm : i d≠0 := by
      rcases hd with h|h
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact hb.law.marks _ (hs hi) j
      exact h.2.1
    have ho := (mem_filter.mp (mem_filter.mp hi).1).2.1
    have hj : g.target P F d=J := Era.Docket.alone_here ho hm
    exact (graph g P ∅).lift_walk ((add_walk g P ∅).mpr (join c hj)) add_sub
  exact charge_ok c hb.market (hs.trans hb.law.listed) (fun i hi => (mem_filter.mp hi).2.2.2.1)

def orderBook (J : Finset V) := (u.stem k take J).pack c.clock

theorem rule (J : Finset V) : Call c J (names J) (u.orderBook k take J) :=
  (u.stem k take J).call (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)
    (fun _ hi => (mem_filter.mp hi).2.2.2.1)
    (by intro hx i _ v;rw [Kind.view,hx];rfl)
    (inside_direct _ _) (fun _ => Subset.refl _)

theorem fresh (J : Finset V) (hi : i ∈ (u.orderBook k take J).entries) (O : Finset (Finset V)) :
    silentOn (O.biUnion names) i := by
  intro d hd
  by_contra hn
  obtain ⟨K,_,hm⟩ := mem_biUnion.mp hd
  have hj : K=J := (u.owner _ _ hm).symm.trans (Era.Docket.alone_here ((u.rule k take J).early _ hi).1 hn)
  exact hn ((mem_filter.mp hi).2.2.2.2 _ (hj ▸ hm))

theorem groups (O : Finset (Finset V)) :
    (O : Set (Finset V)).PairwiseDisjoint (fun J => (u.orderBook k take J).entries) := by
  intro J _ K _ hne
  exact disjoint_left.mpr fun i hi hk => hne (singleton_inj.mp
    (((u.rule k take J).early i hi).1.symm.trans ((u.rule k take K).early i hk).1))

theorem aggregate (O : Finset (Finset V)) :
    (O.biUnion fun J => (u.orderBook k take J).base)=(O.biUnion names).image g.ask := by
  change (O.biUnion fun J => (names J).image g.ask)=(O.biUnion names).image g.ask
  ext p
  simp only [mem_biUnion,mem_image]
  constructor
  · rintro ⟨J,hJ,d,hd,h⟩
    exact ⟨d,⟨J,hJ,hd⟩,h⟩
  rintro ⟨d,⟨J,hJ,hd⟩,h⟩
  exact ⟨J,hJ,d,hd,h⟩

omit [QCode V] [QCode E] [QCode D] in
omit u q₀ [DecidableEq V] [Fintype D] [Fintype V] in
theorem count_limit {n : ℕ} (hO : O.card ≤ Grades.groups n) (hf : ∀ J,(names J).card ≤ n) :
    (O.biUnion names).card ≤ Grades.roots n :=
  (card_biUnion_le_card_mul O names n (fun J _ => hf J)).trans (Nat.mul_le_mul_right n hO)

omit [QCode V] [QCode E] [QCode D] in
theorem capacity (hO : O.card ≤ Grades.groups Grades.seats) :
    (O.biUnion names).card ≤ Grades.roots Grades.seats :=
  count_limit hO u.fit

omit u q₀ in
theorem dimensions (n : ℕ) : (parameters n).n=n ∧ (parameters n).b=Grades.groups n := ⟨rfl,rfl⟩

omit u q₀ in
theorem setup_info (k : Kind) (hk : k.base=false) :
    rootCap k.base=Grades.roots Grades.seats ∧ k.setup.n=Grades.seats ∧
      k.setup.b=Grades.groups Grades.seats := by
  unfold Kind.setup settings
  have h : widthOf k.base=Grades.seats := ite_eq_right (Bool.eq_false_iff.mp hk)
  rw [h]
  exact ⟨ite_eq_right (Bool.eq_false_iff.mp hk),dimensions _⟩

theorem table (hk : k.base=false) (hO : O.card ≤ Grades.groups Grades.seats)
    (hB : B ⊆ g.labels P h) (hm : Port.Resolves (O.biUnion names) B) :
    Group g P F h Y T s b k ∅ (O.biUnion names) B O (u.orderBook k take) := by
  obtain ⟨hbase,hn,hcount⟩ := setup_info k hk
  have hx := u.aggregate k take O
  refine ⟨hB,(u.capacity hO).trans_eq hbase.symm,by rw [card_empty];exact Nat.zero_le _,?_,?_,?_,?_,
    hO.trans_eq hcount.symm,u.groups k take O,fun J _ _ hi => u.fresh k take J hi O,?_⟩
  · rw [hx]
    have hu := (card_image_le (f:=g.ask) (s:=O.biUnion names)).trans (u.capacity hO)
    rw [hbase]
    exact hu.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  · rw [hx]
    exact ⟨disjoint_empty_right _,inside_direct _ _,fun _ => ⟨rfl,rfl⟩⟩
  · rw [hx]
    exact direct hm
  · intro i _ d hd
    exact (notMem_empty d hd).elim
  exact fun J _ => (card_image_le.trans (u.fit J)).trans_eq hn.symm

end Ordinary
end
end R65.Supply.Pins
