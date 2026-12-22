import RP.SF167.PriceLocation
namespace R67.Auction
open Finset
open scoped Classical
noncomputable section
variable {T X : Type} [DecidableEq T] {d : Desk T} {b : Server T X} {s t : T → ℚ}


structure Visible (d : Desk T) (b : Server T X) : Prop where
  same : ∀ {s t : T → ℚ},(∀ i∈d.keys,s i=t i) → b.test s=b.test t
  level : ∀ {s t : T → ℚ},(∀ i∈d.keys,s i=t i) → ∀ i∈d.keys,b.level s i=b.level t i
  range : ∀ s i,i ∈ d.keys → 0 ≤ b.level s i ∧ b.level s i ≤ massCap
end
end R67.Auction
namespace R67.Pricing
open Finset Price
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P : Finset E} {h : History E}
    {s t : Mask D → ℚ} {i : Mask D}
    (T : Atlas) (hh : g.Progress P g.cost h) (q : Display g P h)
    (hs : announced g P h s) (ht : announced g P h t)
    (he : ∀ i∈g.labels P h,s i=t i)

variable [QCode E] [QCode V] [QCode D] [Fintype E] {hp : (g.labels P h).Nonempty}

include he in
theorem rank_repeated : rankSearch g P h hp s=rankSearch g P h hp t := by
  have ha : (desk g P h hp).award s=(desk g P h hp).award t := by
    funext u
    by_cases hu : u∈g.labels P h
    · rw [Auction.Desk.award,Auction.Desk.award,Auction.Desk.shown,Auction.Desk.shown,he u hu]
    have hz : g.publicTime P h u=0 := le_antisymm
      (le_of_not_gt (fun h => hu (Net.exposure_iff.mp h))) (g.public_nn ..)
    simp [Auction.Desk.award,desk,hz]
  have hv : prizes g P h hp s=prizes g P h hp t := by
    funext K
    unfold prizes
    rw [ha]
  rw [rankSearch,rankSearch]
  have hw : rankOrder g P h hp s=rankOrder g P h hp t := by
    funext u
    unfold rankOrder
    rw [hv]
  rw [hw]
  have hu : contenders g P h hp s=contenders g P h hp t := by
    unfold contenders
    rw [hv,ha]
  rw [hu]

theorem visible (M : Setup) (hp : (g.labels P h).Nonempty) :
    Auction.Visible (desk g P h hp) (M.propose T hh hp) := by
  let := R67.resident hh hp
  refine ⟨?_,?_,?_⟩
  · intro s t he
    change Parcel.dualTest g P h hp M (Parcel.first D) s=Parcel.dualTest g P h hp M (Parcel.first D) t
    rw [Parcel.dualTest,Parcel.dualTest,rank_repeated he,repeated he]
  · intro s t he i hi
    exact level_same T hh he (Parcel.spread hh (Parcel.first D)).panel hi
  intro s i hi
  exact (Parcel.spread hh (Parcel.first D)).panel.level_ok hh T hi
end
end R67.Pricing
