import RP.SF165.Supply.Entitlement

/-! From a real roster entry to a chargeable owner batch. Base tasks
and advertised names can be confined to separate portions of its
physical material. No route or row valuation is an algorithm input. -/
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

open Grades (inv reach visits indexAt maximum_bound index_low)

structure Books (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ)
    (b : ListOf D) : Prop where
  history : g.Progress P g.cost h
  market : Stated g P h s
  law : Law g P h b
  near : b.near g P h Grades.reach
  time : ∀ i ∈ b.enabled,g.lastVisit P h i ≤ Grades.inv*g.publicTime P h i

variable [Fintype E] in
omit [QCode V] [QCode E] in
theorem books (hh : g.Progress P g.cost h) (hs : Stated g P h s)
    (d : D) (x : (spread hh d).Idx) : Books g P h s (contents hh d x) := by
  have h₁ := actual_list hh x.1.isLt d ((sheets g P h (indexAt x.1.val)).get_mem x.2)
  refine ⟨hh,hs,h₁.1,h₁.2.1.mono ?_,?_⟩
  · exact_mod_cast (maximum_bound Grades.limitAt x.1.isLt).trans (Nat.le_succ _)
  intro i hi
  refine (Badge.exposure_le hh (lt_of_lt_of_le (by decide : 0<2) (index_low _))
    (h₁.2.2.1 hi)).trans (mul_le_mul_of_nonneg_right ?_ (g.public_nn ..))
  exact_mod_cast (maximum_bound id x.1.isLt).trans (Nat.le_succ _)

omit [QCode V] [QCode E] [QCode D] in
theorem Books.view (a : Books g P h s b) (k : Kind) :
    Books g P h s (k.view g P h b) := by
  refine ⟨a.history,a.market,k.law a.history a.law,k.near a.near,?_⟩
  intro i hi
  apply a.time
  unfold Kind.view at hi
  split at hi
  · exact hi
  exact (mem_filter.mp hi).1

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem duration_sum (hc : ActualClock g P F h Y T) (hi : i ∈ g.labels P h) :
    sumOver g T (fun _ U => if word g U=i then 1 else 0) = g.publicTime P h i := by
  rw [label_bill hc (fun j => if j=i then 1 else 0)]
  simp [ite_mul,hi]

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem duration_cap (hc : ActualClock g P F h Y T) (hi : i ∈ g.labels P h)
    {z : Finset V → ℚ} (hz : ∀ U,z U≤1) :
    sumOver g T (fun _ U => if word g U=i then z U else 0) ≤ g.publicTime P h i := by
  apply le_trans _ (duration_sum hc hi).le
  apply sums
  intro r _ U _
  split
  · exact hz _
  exact le_rfl

variable {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ}

def parcel (P W L : Finset E) (H : Finset D) (t : Task V D) :=
  Sum.elim (fun _ => material P W H) (fun _ => add D (P ∪ L)) t

def strand (g : Net V E D) (P A W L : Finset E) (H : Finset D) (t : Task V D) :=
  if he : ∃ K ⊆ parcel P W L H t,Trace (graph g P H) (material P A H) t K
  then he.choose else ∅

theorem strand_ok {t : Task V D}
    (hp : parcel P W L H t ⊆ material P A H)
    (hw : (graph g P H).walk (parcel P W L H t)
      ((graph g P H).ask t).1 ((graph g P H).ask t).2) :
    strand g P A W L H t ⊆ parcel P W L H t ∧
      Trace (graph g P H) (material P A H) t (strand g P A W L H t) := by
  have h₁ := Trace.exists_of hp hw
  rw [strand,dite_eq_left h₁]
  exact h₁.choose_spec

structure Plan (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ)
    (b : ListOf D) (full : Bool) (H : Finset D)
    (A W L : Finset E) (Y₀ : Finset (V × V)) (S : Finset (Mask D))
    (α : Mask D → Bool) (z₀ : Finset V → ℚ) : Prop where
  sheet : Books g P h s b
  stock : W ⊆ A
  primary : L ⊆ A
  basis : ∀ p ∈ Y₀,g.walk (P ∪ L) p.1 p.2
  eligible : S ⊆ b.enabled
  quiet : ∀ i ∈ S,silentOn H i
  alternate : ∀ i ∈ S,α i=true → full=true ∧ flexible g P h s i
  covers : ∀ i ∈ S,∀ d,available b S α i d →
    (graph g P H).walk (material P W H) (g.ask d).1 (g.ask d).2
  rates : ∀ U,0 ≤ z₀ U ∧ z₀ U≤1

namespace Plan
variable (a : Plan g P h s b full H A W L Y₀ S α z₀)
include a

theorem root {t : Task V D} (ht : t ∈ jobs D Y₀) :
    strand g P A W L H t ⊆ add D (P ∪ L) ∧
      Trace (graph g P H) (material P A H) t (strand g P A W L H t) := by
  obtain ⟨p,hp,rfl⟩ := mem_map.mp ht
  apply strand_ok
  · exact Subset.trans (Finset.map_subset_map.mpr (union_subset_union (Subset.refl P) a.primary)) add_sub
  exact (add_walk g P H).mpr (a.basis _ hp)

theorem option (hi : i ∈ S) (hd : available b S α i d) :
    strand g P A W L H (Sum.inl d) ⊆ material P W H ∧
      Trace (graph g P H) (material P A H) (Sum.inl d) (strand g P A W L H (Sum.inl d)) := by
  apply strand_ok
  · intro t ht
    change t ∈ material P W H at ht
    rcases t with e|d
    · exact inl_mem_disjSum.mpr (union_subset_union (Subset.refl P) a.stock (inl_mem_disjSum.mp ht))
    exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp ht)
  exact a.covers _ hi _ hd

def pack (hc : ActualClock g P F h Y T) : Batch g P F h Y T s b full H where
  clock := hc
  history := a.sheet.history
  market := a.sheet.market
  law := a.sheet.law
  near := a.sheet.near
  carrier := A
  base := Y₀
  entries := S
  eligible := a.eligible
  quietRows := a.quiet
  duration := fun _ hi => a.sheet.time _ (a.eligible hi)
  alt := α
  flexibleAt := a.alternate
  route := strand g P A W L H
  root := fun _ ht => (a.root ht).2
  active := fun _ hi _ hd => (a.option hi hd).2
  slope := z₀
  floor := fun U => (a.rates U).1
  budget := fun _ hi => duration_cap hc (a.sheet.law.listed (a.eligible hi)) (fun U => (a.rates U).2)

end Plan

end
end R65.Supply.Pins
