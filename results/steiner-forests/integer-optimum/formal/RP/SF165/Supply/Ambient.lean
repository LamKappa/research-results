import RP.SF165.Supply.Trace
import RP.SF165.Supply.Frame
import RP.SF165.Supply.Search

/-! The original stamps are not recomputed in the temporary graph.
An auxiliary edge carries no positive ordinary load on the retained rows. -/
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


def material (P A : Finset E) (H : Finset D) : Finset (Material E D) := (P ∪ A).disjSum H

omit [DecidableEq D] [Fintype D] [QCode E] [QCode D] in
theorem add_sub : add D (P ∪ A) ⊆ material P A H := by
  intro t ht
  obtain ⟨e,he,rfl⟩ := mem_map.mp ht
  exact inl_mem_disjSum.mpr he

theorem bill (g : Net V E D) (P A : Finset E) (H : Finset D) :
    (graph g P H).bill (material P A H) = g.bill (A \ P) := by
  rw [price]
  congr 1
  ext e
  simp only [ship,mem_sdiff,mem_toLeft,material,inl_mem_disjSum,mem_union]
  tauto

theorem priced (g : Net V E D) (P A : Finset E) (H : Finset D) :
    (graph g P H).bill (material P A H) ≤ g.bill A :=
  (bill g P A H).trans_le (g.bill_mono sdiff_subset)

omit [DecidableEq E] [Fintype V] [DecidableEq D] [Fintype D] [QCode V] [QCode D] [QCode E] in
theorem free (hp : g.closed P (tag U)) (he : e ∈ P) :
    g.cap (tag U) e=0 :=
  ite_eq_left (sub_eq_zero.mpr (hp _ he))

theorem crossings (hp : g.closed P (tag U)) (hs : silentOn H (word g U)) (A : Finset E) :
    (graph g P H).crossingSet (material P A H) (tag U)=add D (g.crossingSet A (tag U)) := by
  ext m
  rcases m with e|d
  · rw [R67.Net.crossingSet,mem_filter,material,inl_mem_disjSum,mem_union,
      paid_mem,R67.Net.crossingSet,mem_filter]
    change (e ∈ P ∨ e ∈ A) ∧ g.jump (tag U) e ≠ 0 ↔ _
    exact ⟨fun h => ⟨h.1.resolve_left (fun he => h.2 (sub_eq_zero.mpr (hp e he))),h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  rw [iff_false_intro aux_not_paid,iff_false]
  intro h
  have hd : d ∈ H := inr_mem_disjSum.mp (mem_filter.mp h).1
  apply (mem_filter.mp h).2
  simpa only [R67.Net.jump,graph,Sum.elim_inr,ite_eq_left hd,word,R67.Net.sig] using hs d hd

theorem width (hp : g.closed P (tag U)) (hs : silentOn H (word g U)) (A : Finset E) :
    (graph g P H).width (material P A H) (tag U)=g.width A (tag U) := by
  rw [R67.Net.width,crossings hp hs]
  exact card_map _

theorem physical (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    {f : Material E D} (hf : f ∈ material P A H) :
    sumOver g T (fun _ U => if silentOn H (word g U) then
      (graph g P H).cap (tag U) f else 0) ≤ (graph g P H).cost f := by
  rcases f with e|d
  · by_cases he : e ∈ P
    · have hz : (graph g P H).cost (Sum.inl e)=0 := ite_eq_left he
      rw [hz]
      have h0 : sumOver g T (fun _ _ => 0)=0 := by simp [sumOver]
      refine le_trans (sums ?_) h0.le
      intro r hr U hu
      split
      · exact (free (frozen hc hr hu) he).le
      exact le_rfl
    have hz : (graph g P H).cost (Sum.inl e)=g.cost e := ite_eq_right he
    rw [hz]
    have ht : sumOver g T (fun _ U => g.cap (tag U) e) ≤ g.cost e := by
      rw [R67.Era.sumOver_eq P F g h hc (fun l => g.cap l e)]
      exact (g.ledger_funded hh).price _
    refine le_trans (sums ?_) ht
    intro r _ U _
    split
    · exact le_rfl
    exact g.cap_nn ..
  have hd : d ∈ H := inr_mem_disjSum.mp hf
  have hz : sumOver g T (fun _ _ => 0)=(graph g P H).cost (Sum.inr d) := by simp [sumOver,graph]
  refine le_trans (sums ?_) hz.le
  intro r _ U _
  split
  next hs =>
    apply le_of_eq
    apply free (P:={Sum.inr d}) _ (mem_singleton_self _)
    intro e he
    rw [mem_singleton.mp he]
    simpa only [graph,Sum.elim_inr,ite_eq_left hd] using
      (show tag U (g.ask d).1 = tag U (g.ask d).2 from sub_eq_zero.mp (hs d hd))
  exact le_rfl

theorem funded (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hs : S ⊆ g.labels P h) (hm : ∀ i ∈ S,silentOn H i)
    (hp : ∀ i ∈ S,∃ d,i d≠0 ∧ (graph g P H).walk (material P A H)
      (g.ask d).1 (g.ask d).2) :
    ∑ i ∈ S,g.publicTime P h i ≤ (graph g P H).bill (material P A H) := by
  let v : Mask D → ℚ := fun i => if i ∈ S then 1 else 0
  have he : (∑ i ∈ S,g.publicTime P h i) =
      sumOver g T (fun _ U => v (word g U)) := by
    rw [label_bill hc v]
    have eq : (g.labels P h).filter (fun i => i ∈ S) = S := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp (fun h => hs h))
    simp only [v,ite_mul,one_mul,zero_mul,←sum_filter,eq]
  rw [he,bill]
  refine le_trans (sums ?_) (residual_price hc hh _)
  intro r hr U hu
  unfold v
  split
  next hS =>
    have h₁ := frozen hc hr hu
    have h₂ := hm _ hS
    have ht : 0 < (graph g P H).width (material P A H) (tag U) := by
      obtain ⟨d,hd,hwalk⟩ := hp _ hS
      by_contra! hh'
      have h0 : (graph g P H).crossingSet (material P A H) (tag U)=∅ :=
        card_eq_zero.mp (Nat.eq_zero_of_le_zero hh')
      apply hd
      apply sub_eq_zero.mpr
      apply (graph g P H).walk_const hwalk
      intro e he
      apply sub_eq_zero.mp
      by_contra hne
      have hbad : e ∈ (graph g P H).crossingSet (material P A H) (tag U) := mem_filter.mpr ⟨he,hne⟩
      exact (notMem_empty e) (h0 ▸ (show e ∈
        (graph g P H).crossingSet (material P A H) (tag U) from hbad))
    have h₃ : P ∪ (A \ P) = P ∪ A := by ext; simp
    have hw := width h₁ h₂ (A \ P)
    rw [material,h₃] at hw
    rw [←hw]
    exact_mod_cast ht
  exact Nat.cast_nonneg _

end
end R65.Supply.Pins
