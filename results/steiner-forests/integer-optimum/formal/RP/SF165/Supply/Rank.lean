import RP.SF165.Supply.Limits
import RP.SF167.Saturation

/-! Lifted sales with a constant arbitrary rank cutoff. The interface separates
the multiplier, the public award vector, and the rank cutoff. Actual orders and
the realizing graph are the same types as in the frozen R67 modules. -/
namespace R65.Supply
noncomputable section
open Finset R67
open scoped Classical

variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
    (g : Net V E D) (P : Finset E) (h : History E) (ρ : ℚ) (w : Mask D → ℚ)

def Successful (t : Pricing.Order E D) : Prop :=
  Pricing.accepted g P h t ∧ (∀ i ∈ t.names, 0 < w i) ∧
    ρ*t.cost < ∑ i ∈ t.names, w i

def Rejects (k : ℕ) : Prop :=
  ∀ b : Bid E D, Bid.certified g P b → b.claim ⊆ g.labels P h →
    dim (rows id b.claim) ≤ k → (∑ i ∈ b.claim,w i) ≤ ρ*g.bill b.buy

variable [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E]
def candidates (k : ℕ) := (Parcel.picks (g.labels P h) k).biUnion
  (fun K => (Lift.menu g P (Pricing.key K)).image (fun Q => (K,Q)))

theorem in_menu (k : ℕ) {K : Finset (Mask D)} {Q : Finset E} :
    (K,Q) ∈ candidates g P h k ↔ K ⊆ g.labels P h ∧ K.card ≤ k ∧ Q ∈ Lift.menu g P (Pricing.key K) := by
  constructor
  · intro hc
    obtain ⟨B,hB,hx⟩ := mem_biUnion.mp hc
    obtain ⟨R,hQ,he⟩ := mem_image.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨(Parcel.in_picks.mp hB).1,(Parcel.in_picks.mp hB).2,hQ⟩
  rintro ⟨h₁,h₂,h₃⟩
  exact mem_biUnion.mpr ⟨_,Parcel.in_picks.mpr ⟨h₁,h₂⟩,mem_image.mpr ⟨_,h₃,rfl⟩⟩

variable {g P h ρ w} {k : ℕ}
theorem rank_menu (hh : g.Progress P g.cost h) {b : Bid E D} (hc : Bid.certified g P b)
    (hb : b.claim ⊆ g.labels P h) (hd : dim (rows id b.claim) ≤ k) :
    ∃ x ∈ candidates g P h k, rows id x.1 = rows id b.claim ∧ g.bill x.2 ≤ g.bill b.buy := by
  obtain ⟨K,hk,hk',he⟩ := row_basis id b.claim
  have hn := hk.trans hb
  have hv : rows id b.claim = rows (Pricing.key K) univ := he.trans (Pricing.key_eq K).symm
  obtain ⟨Q,hQ,hq⟩ := (Lift.offers_exact (g:=g) (P:=P) (Pricing.public_row hh hn) hv).2 b rfl hc
  exact ⟨(K,Q),(in_menu ..).mpr ⟨hn,hk'.trans_le hd,hQ⟩,he.symm,hq⟩


variable (g P h ρ w)
def rankPrizes (K : Finset (Mask D)) :=
  (g.labels P h).filter fun i => i ∈ rows id K ∧ 0 < w i

def contenders (k : ℕ) := (candidates g P h k).filter fun x =>
  ρ*g.bill x.2 < ∑ i ∈ rankPrizes g P h w x.1, w i

def rankOrder (x : Finset (Mask D) × Finset E) : Pricing.Order E D :=
  let K := rankPrizes g P h w x.1
  ⟨Cycles.reduced g P x.2 K,K,g.bill x.2⟩

def rankSearch (k : ℕ) : Option (Pricing.Order E D) :=
  ((contenders g P h ρ w k).serial.head?).map (rankOrder g P h w)

variable {g P h ρ w}
theorem rank_hit (hp : 0 ≤ ρ) {t : Pricing.Order E D}
    (he : rankSearch g P h ρ w k = some t) : Successful g P h ρ w t := by
  obtain ⟨⟨K,Q⟩,hx,rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hk,hg⟩ := mem_filter.mp (mem_serial.mp (List.mem_of_mem_head? hx))
  obtain ⟨_,_,hq⟩ := (in_menu ..).mp hk
  have hd := (Lift.sound hq).2
  rw [Pricing.key_eq] at hd
  let U := rankPrizes g P h w K
  have sub : rows id U ≤ rows id K := rows_le.mpr fun _ hi => (mem_filter.mp hi).2.1
  have hD : Lift.detects g P Q (rows id U) := fun l hl hq' hu => hd l hl hq' (sub hu)
  obtain ⟨b,hb,hc,_,hv⟩ := Lift.certificate hD
  have hu : U.Nonempty := by
    by_contra hn
    change ρ*g.bill Q < ∑ i ∈ U,w i at hg
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hg
    exact hg.not_ge (mul_nonneg hp (g.bill_nn _))
  have hc' := Cycles.covers hv
  rw [hb,hc] at hc'
  exact ⟨⟨rfl,rfl,filter_subset ..,hu,hc'⟩,fun _ hi => (mem_filter.mp hi).2.2,hg⟩

theorem rank_miss (hh : g.Progress P g.cost h) (hp : 0 ≤ ρ)
    (hu : ∀ i,0 ≤ w i)
    (he : rankSearch g P h ρ w k = none) : Rejects g P h ρ w k := by
  intro b hc hb hd
  obtain ⟨x,hx,hx',hv⟩ := rank_menu hh hc hb hd
  let A := rankPrizes g P h w x.1
  have hs : (∑ i ∈ b.claim,w i) ≤ ∑ i ∈ A,w i := by
    let B := b.claim.filter fun i => 0 < w i
    have hB : B ⊆ A := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hb h₁,hx'.symm ▸ row_mem id h₁,h₂⟩
    have hl : ∑ i ∈ B,w i = ∑ i ∈ b.claim,w i := by
      apply sum_subset (filter_subset ..)
      intro i hi hn
      exact le_antisymm (le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi,h⟩))) (hu i)
    rw [←hl]
    exact sum_le_sum_of_subset_of_nonneg hB fun i _ _ => hu i
  have hn : ¬ ρ*g.bill x.2 < ∑ i ∈ A,w i := by
    intro h'
    have hl := mem_serial.mpr (show x ∈ contenders g P h ρ w k from mem_filter.mpr ⟨hx,h'⟩)
    have ht : (contenders g P h ρ w k).serial.head? = none := Option.map_eq_none_iff.mp he
    rw [List.head?_eq_none_iff.mp ht] at hl
    contradiction
  exact hs.trans ((le_of_not_gt hn).trans (mul_le_mul_of_nonneg_left hv hp))


/- The search covers every physically measurable subspace up to the fixed cutoff,
even when it has many more rows than the number of generators. -/
omit [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E] in
theorem Rejects.cut (hr : Rejects g P h ρ w k)
    {B : Finset (Mask D)} {Q : Finset E}
    (hb : B ⊆ g.labels P h) (hk : dim (rows id B) ≤ k)
    (he : Lift.detects g P Q (rows id B)) : (∑ i ∈ B,w i) ≤ ρ*g.bill Q := by
  obtain ⟨b,hq,hc,_,hv⟩ := Lift.certificate he
  rw [← hq,← hc]
  exact hr _ hv (hc.symm ▸ hb) (hc.symm ▸ hk)

end
end R65.Supply
