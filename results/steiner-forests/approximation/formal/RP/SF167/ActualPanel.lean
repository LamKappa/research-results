import RP.SF167.WeightedBill
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}

open Pricing Sweep
variable {s w : Mask D → ℚ} {hp : (g.labels P h).Nonempty}
    {hh : g.Progress P g.cost h} {hs : announced g P h s}
    {key : Mask D → D} {x : E → Mask D}


omit [Fintype E] in
theorem same_levels (hh : g.Progress P g.cost h) (A : Price.Atlas) (hs : announced g P h s)
    (w : Mask D → ℚ) (L : Levels g P h) (f : L.Idx → ListOf D)
    (hl : ∀ x, Law g P h (f x)) (he : ∀ x : L.Idx,L.offer x.1 x.2 = showList (hl x)) :
    L.panel.mean (L.panel.bill hh A hs w) = averageLevel L f (contribution hh A hs w) := by
  unfold averageLevel
  apply congrArg L.panel.mean
  funext j
  let x := L.slot j
  have hg : L.panel.menu j = showList (hl x) := he x
  rw [contribution,dite_eq_left (hl x)]
  simp only [Panel.bill,Panel.rate,Panel.board,hg]

theorem levels_eq [QCode D] (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (A : Price.Atlas) (hs : announced g P h s) (w : Mask D → ℚ) (d : D) :
    let N := (spread hh d).panel
    (desk g P h hp).account s (N.level hh A s) w =
      across g P h d (contribution hh A hs w) := by
  intro N
  have hl : ∀ x : (spread hh d).Idx,Law g P h (contents hh d x) := by
    rintro ⟨j,k⟩
    exact (actual_list hh j.isLt d ((sheets g P h (indexAt j.val)).get_mem k)).1
  rw [N.account hh A hs w,← agrees hh d]
  exact same_levels hh A hs w (spread hh d) (contents hh d) hl (fun _ => rfl)

variable [QCode D] [QCode E] [QCode V]
theorem rank_bound (hh : g.Progress P g.cost h) (hs : announced g P h s)
    (hn : rankSearch g P h hp s = none) :
    ∀ w : Bid E D,Bid.certified g P w → w.claim ⊆ g.labels P h → dim (rows id w.claim) ≤ 3 →
      (∑ i ∈ w.claim,prizes g P h s (desk g P h hp).tol i) ≤ p*g.bill w.buy := by
  intro w hc ht hl
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (rank_miss hh hn hc ht hl)
  intro i hi
  have hx : s i ≤ (desk g P h hp).cap i := (hs i (ht hi)).2
  rw [Auction.Desk.award,Auction.Desk.shown,min_eq_right hx]
  rfl

theorem proper [Nonempty D] (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (hf : Usable cfg) (ha : Every g cfg A) :
    g.Compares P h hp (output A hh hp cfg) := by
  intro F hF N prices K L hL
  obtain ⟨T,hT⟩ := Clock.build hL 0
  obtain ⟨x,hx⟩ := g.routes_of_completion hF.serves
  obtain ⟨key,hk,hw,hr⟩ := actual_removal hT hh hF hx hp
  let w := cash g P F T key (extras g P F h T x)
  let d := first D
  let B := (spread hh d).panel
  refine ⟨w,hw,hr,fun _ _ _ => success hh d,fun i _ => hw i,?_⟩
  intro s hs he
  obtain ⟨hn,ht⟩ := rejected hh d (within_cap hs) he
  have hV := (g.vol_cover hh g.nn (g.covers_true hF.serves)).trans_eq (g.value_true F)
  refine ⟨fun _ h => B.level_ok hh A h,fun _ h hh' => B.off hh A hs h hh',?_⟩
  have hm := bill_bound hT hh hF hx ((g.group_volume hL).trans hV) hf ha hk hp
    (within_cap hs) (rank_bound hh (within_cap hs) hn) ht
  exact (levels_eq hh hp A (within_cap hs) w d).trans_le hm

theorem front_valid (hf : Usable cfg) (ha : Every g cfg A)
    {es : List E} (hg : g.possible) (hall : ∀ i,i ∈ es) :
    Front.Valid (cfg.market A g es) g es := by
  rw [cfg.market_eq A hg hall]
  apply g.ordered_valid es hg hall
  intro P hp
  have hh := g.ordinary_spec hg es hall P
  let := R67.resident hh hp
  exact proper hh hp hf ha

end
end R67.Era.Season.Scene
