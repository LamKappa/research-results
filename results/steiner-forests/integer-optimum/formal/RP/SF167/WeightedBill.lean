import RP.SF167.RealBill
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

variable [QCode D]
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hF : g.Minimal P F) (hw : g.Routing P F x) (hy : Y ≤ g.bill F)
    (hf : Usable cfg) (ha : Every g cfg A) (hk : Latest g P h key)
    (hp : (g.labels P h).Nonempty) (hs : announced g P h s)
    (hr : ∀ w : Bid E D,Bid.certified g P w → w.claim ⊆ g.labels P h →
      dim (rows id w.claim) ≤ 3 →
      (∑ i ∈ w.claim,prizes g P h s (desk g P h hp).tol i) ≤ p*g.bill w.buy)
    (ht : Rejection g P h cfg d s (desk g P h hp).tol)
include hc hF hw hy hf ha hk hr ht

theorem tier_bound {n : ℕ} (hn : n < visits) :
    average (sheets g P h (indexAt n)) (fun z =>
      contribution hh A hs (cash g P F T key (extras g P F h T x)) (realList g P h n d z)) ≤
        target g P F h Y + p*(500*(2*ε*g.bill F + slice g P h n)) := by
  apply any_size (enough_tier (indexAt n))
  intro hN h₁
  obtain ⟨a,he⟩ := make (tune:=hN) hc hh hF hw hy
  have hlim : threshold rounds ≤ seatsAt (indexAt n) := by
    have hl : baseRank ≤ 25*baseRank := Nat.le_mul_of_pos_left _ (by decide)
    unfold threshold rounds
    rw [seatsAt,←h₁]
    exact Nat.mul_le_mul_right _ hl
  have hb := average_mono (l:=sheets g P h (indexAt n)) (fun z hz =>
    actual_spectrum (a:=a) hn h₁ hf z hz hs hp hr ht hk ha)
  rw [he,average_plus,average_flat (sheets_nonempty hh n),←average_mul,←average_mul] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (a.sweep_loss hn d hlim) (by norm_num)) p_pos.le))

theorem bill_bound :
    across g P h d (contribution hh A hs (cash g P F T key (extras g P F h T x))) ≤
      burden (g.volume h P) (g.bill F) Y := by
  have hv : 0 < (List.range visits).length := by rw [List.length_range]; exact Sweep.positive
  have hB := average_mono (l:=List.range visits) (fun _ h =>
    tier_bound hc hh hF hw hy hf ha hk hp hs hr ht (List.mem_range.mp h))
  rw [average_plus,average_flat hv,←average_mul,←average_mul,average_plus,average_flat hv] at hB
  have hV := (g.vol_cover hh g.nn (g.covers_true hF.serves)).trans_eq (g.value_true F)
  have hl := (visits_range hh).trans (mul_le_mul_of_nonneg_left hV eps_pos.le)
  refine hB.trans ?_
  unfold target burden
  have he := mul_le_mul_of_nonneg_left hl p_pos.le
  have hp₀ := mul_le_of_le_one_left (mul_nonneg eps_pos.le (g.bill_nn F)) Auction.p_le
  linarith only [he,hp₀,mul_nonneg eps_pos.le (g.bill_nn F)]

end
end R67.Era.Season.Scene
