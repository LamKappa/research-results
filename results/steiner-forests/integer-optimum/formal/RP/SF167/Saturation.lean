import RP.SF167.RankSale
import RP.SF167.MaskList

/-! In the rank menu the supported masks may be represented implicitly.
Testing whether a row is seen amounts to solving binary equality constraints. -/
namespace R67.Lift
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype D] [DecidableEq D]
    (g : Net V E D) (P Q : Finset E) (S : Finset (Mask D))

def full : Bid E D := ⟨Q,univ.filter (g.realizes P Q),S⟩

omit [DecidableEq E] in
theorem extends_masks {b : Bid E D} (hc : Bid.certified g P b) :
    Bid.certified g P (full g P b.buy b.claim) := by
  refine ⟨fun _ h => (mem_filter.mp h).2,?_⟩
  intro x hx he
  apply hc.2 _ hx
  funext j
  exact congrFun he ⟨j.val,mem_filter.mpr ⟨mem_univ _,hc.1 j.val j.property⟩⟩

variable [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
theorem full_ok (hd : detects g P Q (rows id S)) : Bid.certified g P (full g P Q S) := by
  obtain ⟨b,hb,hc,_,hv⟩ := certificate hd
  rw [← hb,← hc]
  exact extends_masks g P hv

omit [DecidableEq V] in
theorem seen_test (i : Mask D) :
    (full g P Q S).seen i ↔ ¬ ∃ l, g.closed P l ∧ g.closed Q l ∧ g.sig l=i := by
  constructor
  · rintro ⟨z,hz,hn⟩ ⟨l,hp,hq,rfl⟩
    exact hn (g.mask_orthogonal (mem_filter.mp hz).2 hp hq)
  intro he
  have kn : i ≠ 0 := by
    intro ht
    apply he
    exact ⟨0,fun _ _ => rfl,fun _ _ => rfl,by rw [ht];funext d;simp [Net.sig]⟩
  have h : detects g P Q (rows id {i}) := by
    rw [Binary.singleton]
    intro l hl hq h'
    exact (Binary.unique_span h').resolve_right (fun h₀ => he ⟨_,hl,hq,h₀⟩)
  obtain ⟨b,hb,hc,_,hd⟩ := certificate h
  obtain ⟨x,hx,hn⟩ := Bid.noticed hd (hc.symm ▸ mem_singleton_self i) kn
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,hb ▸ hd.1 _ hx⟩,hn⟩
theorem compact_same [QCode V] [QCode D] (i : Mask D) :
    (Cycles.reduced g P Q S).seen i ↔ (full g P Q S).seen i :=
  (Cycles.same_test g P Q S i).trans (seen_test g P Q S i).symm
end
end R67.Lift

namespace R67.Pricing
open Finset Submodule Auction
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [DecidableEq D]
    [QCode D] [QCode E] [QCode V] [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty)

def rankOrder (s : Mask D → ℚ) (x : Finset (Mask D) × Finset E) : Order E D :=
  let K := prizes g P h hp s x.1
  ⟨Cycles.reduced g P x.2 K,K,g.bill x.2⟩
def rankSearch (s : Mask D → ℚ) : Option (Order E D) :=
  ((contenders g P h hp s).serial.head?).map (rankOrder g P h hp s)

variable {g P h hp} {s : Mask D → ℚ}
theorem rank_hit {t : Order E D}
    (he : rankSearch g P h hp ((desk g P h hp).shown s) = some t) :
    (desk g P h hp).used s t ∧ accepted g P h t := by
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
  have hv := mem_serial.mp (List.mem_of_mem_head? hx)
  obtain ⟨b,ha,hu,h₁,h₂⟩ := profitable (s:=s) hv
  have hc := Cycles.covers ha.2.2.2.2
  rw [h₁,← ha.1,h₂] at hc
  have hk : b.cost = g.bill x.2 := ha.2.1.trans (congrArg g.bill h₁)
  have hn := ha.2.2.1
  have hm := ha.2.2.2.1
  unfold Desk.used at hu
  rw [h₂,hk] at hu
  rw [h₂] at hn hm
  exact ⟨hu,rfl,rfl,hn,hm,hc⟩

theorem rank_miss (hh : g.Progress P g.cost h) (he : rankSearch g P h hp s = none)
    {b : Bid E D} (hc : Bid.certified g P b) (hb : b.claim ⊆ g.labels P h)
    (hd : dim (rows id b.claim) ≤ 3) :
    (∑ i ∈ b.claim,(desk g P h hp).award s i) ≤ p*g.bill b.buy := by
  obtain ⟨x,hx,hx',hu⟩ := rank_menu hh hc hb hd
  let m := desk g P h hp
  let A := prizes g P h hp s x.1
  have hs : (∑ i ∈ b.claim,m.award s i) ≤ ∑ i ∈ A,m.award s i := by
    let B := b.claim.filter fun i => 0 < m.award s i
    have hB : B ⊆ A := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hb h₁,hx'.symm ▸ row_mem id h₁,h₂⟩
    have hl : ∑ i ∈ B,m.award s i = ∑ i ∈ b.claim,m.award s i := by
      apply sum_subset (filter_subset ..)
      intro i hi hn
      exact le_antisymm (le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi,h⟩))) (le_max_left ..)
    rw [←hl]
    exact sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => le_max_left ..
  have hn : ¬ p*g.bill x.2 < ∑ i ∈ A,m.award s i := by
    intro h'
    have hl := mem_serial.mpr (show x ∈ contenders g P h hp s from mem_filter.mpr ⟨hx,h'⟩)
    have ht : (contenders g P h hp s).serial.head? = none := Option.map_eq_none_iff.mp he
    rw [List.head?_eq_none_iff.mp ht] at hl
    contradiction
  exact hs.trans ((le_of_not_gt hn).trans (mul_le_mul_of_nonneg_left hu p_pos.le))

end
end R67.Pricing
