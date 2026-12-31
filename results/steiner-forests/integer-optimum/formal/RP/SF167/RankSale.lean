import RP.SF167.RankMenu
import RP.SF167.Tender

namespace R67.Pricing
open Finset Submodule Auction
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [DecidableEq D]
    [QCode D] [QCode E] [QCode V] [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty)

def key (K : Finset (Mask D)) : ↥K → Mask D := fun i => i.val
omit [DecidableEq D] [QCode D] [Fintype D] in
theorem key_eq (K : Finset (Mask D)) : rows (key K) univ = rows id K := by
  unfold rows
  congr 1
  ext z
  simp [key]

def candidates := (Parcel.picks (g.labels P h) 3).biUnion
  (fun K => (Lift.menu g P (key K)).image (fun Q => (K,Q)))

theorem in_menu {K : Finset (Mask D)} {Q : Finset E} :
    (K,Q) ∈ candidates g P h ↔ K ⊆ g.labels P h ∧ K.card ≤ 3 ∧ Q ∈ Lift.menu g P (key K) := by
  constructor
  · intro hc
    obtain ⟨B,hB,hx⟩ := mem_biUnion.mp hc
    obtain ⟨R,hQ,he⟩ := mem_image.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨(Parcel.in_picks.mp hB).1,(Parcel.in_picks.mp hB).2,hQ⟩
  rintro ⟨h₁,h₂,h₃⟩
  exact mem_biUnion.mpr ⟨_,Parcel.in_picks.mpr ⟨h₁,h₂⟩,mem_image.mpr ⟨_,h₃,rfl⟩⟩

variable {g P h}
omit [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E] in
theorem public_row (hh : g.Progress P g.cost h) {K : Finset (Mask D)} (hk : K ⊆ g.labels P h) :
    ∀ i, ∃ f, g.closed P f ∧ g.sig f=key K i := by
  intro i
  obtain ⟨j,hj,h₀⟩ := mem_image.mp (hk i.property)
  exact ⟨_,(g.ledger_funded hh).old j hj,h₀⟩

theorem rank_menu (hh : g.Progress P g.cost h) {b : Bid E D} (hc : Bid.certified g P b)
    (hb : b.claim ⊆ g.labels P h) (hd : dim (rows id b.claim) ≤ 3) :
    ∃ x ∈ candidates g P h, rows id x.1 = rows id b.claim ∧ g.bill x.2 ≤ g.bill b.buy := by
  obtain ⟨K,hk,hk',he⟩ := row_basis id b.claim
  have hn := hk.trans hb
  have hv : rows id b.claim = rows (key K) univ := he.trans (key_eq K).symm
  obtain ⟨Q,hQ,hq⟩ := (Lift.offers_exact (g:=g) (P:=P) (public_row hh hn) hv).2 b rfl hc
  exact ⟨(K,Q),(in_menu ..).mpr ⟨hn,hk'.trans_le hd,hQ⟩,he.symm,hq⟩

variable (g P h)
def prizes (hp : (g.labels P h).Nonempty) (s : Mask D → ℚ) (K : Finset (Mask D)) :=
  (g.labels P h).filter fun i => i ∈ rows id K ∧ 0 < (desk g P h hp).award s i
def contenders (hp : (g.labels P h).Nonempty) (s : Mask D → ℚ) := (candidates g P h).filter fun k =>
  p*g.bill k.2 < ∑ i ∈ prizes g P h hp s k.1,(desk g P h hp).award s i

variable {g P h hp}
omit [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E] in
theorem broad {K : Finset (Mask D)} (s : Mask D → ℚ) :
    rows id (prizes g P h hp s K) ≤ rows id K :=
  rows_le.mpr fun _ hi => (mem_filter.mp hi).2.1

theorem profitable {s : Mask D → ℚ} {x : Finset (Mask D) × Finset E}
    (hx : x ∈ contenders g P h hp ((desk g P h hp).shown s)) :
    ∃ b : Order E D, accepted g P h b ∧ (desk g P h hp).used s b ∧ b.actual.buy=x.2 ∧
      b.names=prizes g P h hp ((desk g P h hp).shown s) x.1 := by
  rcases x with ⟨K,Q⟩
  obtain ⟨hk,hg⟩ := mem_filter.mp hx
  obtain ⟨_,_,hq⟩ := (in_menu ..).mp hk
  have hd := (Lift.sound hq).2
  rw [key_eq] at hd
  let W := desk g P h hp
  let U := prizes g P h hp (W.shown s) K
  have hD : Lift.detects g P Q (rows id U) := fun l hl hq' hu => hd l hl hq' (broad _ hu)
  obtain ⟨b,hb,hc,_,hv⟩ := Lift.certificate hD
  have ha : ∀ i, W.award (W.shown s) i = W.award s i := by
    intro i
    simp [Desk.award,Desk.shown]
  change p*g.bill Q < ∑ i ∈ U, W.award (W.shown s) i at hg
  simp only [ha] at hg
  have hu : U.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hg
    exact hg.not_ge (mul_nonneg p_pos.le (g.bill_nn _))
  refine ⟨⟨b,U,g.bill Q⟩,⟨hc.symm,by simp [hb],filter_subset ..,hu,hv⟩,
    ⟨filter_subset ..,hu,g.bill_nn _,?_,hg⟩,hb,rfl⟩
  exact fun i hi => (ha i) ▸ (mem_filter.mp hi).2.2

end
end R67.Pricing
