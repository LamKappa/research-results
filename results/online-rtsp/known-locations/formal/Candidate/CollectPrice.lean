import Candidate.VirtualPrice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}


theorem paired_back (h : Pairing d pool se s t o) (inside : x ∈ backbone d pool se t o)
    (hit : a ∈ labelList se t) : house d se t x=some a ↔ center d se t o a=x := by
  constructor
  · intro q;exact (project_eq q o).symm.trans (back_iff.mp inside).2
  · intro q;rw [←q]
    exact (cell_iff.mp (contact_iff.mp (h.center hit)).1).2

theorem split_by_group (h : Pairing d pool se s t o) (nd : X.Nodup)
    (active : X ⊆ backbone d pool se t o)
    (f : V → Rat) (isolated : ∀ x ∈ X, house d se t x=none → f x=0) :
    sumOn X f = sumOn (labelList se t) (fun a =>
      if center d se t o a ∈ X then f (center d se t o a) else 0) := by
  have move (x : V) (m : x ∈ X) :
      f x=sumOn (labelList se t) (billAt d se t x (f x)) := by
    cases e : house d se t x with
    | some a => exact (sum_at h.data h.coarse.ok e _).symm
    | none =>
      rw [isolated x m e,←all_zero (labelList se t)]
      exact sumOn_congr _ (fun a _ => by simp [billAt,e])
  rw [sumOn_congr X move,commute X _ (fun x => billAt d se t x (f x))]
  apply sumOn_congr
  intro a hit
  have eq : sumOn X (fun x => billAt d se t x (f x) a) =
      sumOn X (fun x => if center d se t o a=x then f x else 0) := by
    refine sumOn_congr _ (fun x m => ?_)
    simp only [billAt,paired_back h (active m) hit]
  rw [eq];split
  · rename_i yes;exact isolate yes nd _
  · rename_i no
    conv => rhs;rw [← all_zero X]
    apply sumOn_congr
    intro x m;split
    · rename_i v;exact False.elim (no (v.symm ▸ m))
    · rfl

theorem collect_by_group (h : Pairing d pool se s t o) (nd : X.Nodup)
    (active : X ⊆ backbone d pool se t o) {f : V → Rat} {g : Ball V → Rat}
    (isolated : ∀ x ∈ X, house d se t x=none → f x=0)
    (localPrice : ∀ a ∈ labelList se t, center d se t o a ∈ X →
      f (center d se t o a) ≤ g a)
    (nn : ∀ a ∈ labelList se t, 0 ≤ g a) :
    sumOn X f ≤ sumOn (labelList se t) g := by
  rw [split_by_group h nd active f isolated]
  apply sumOn_mono
  intro a m;split
  · exact localPrice a m (by assumption)
  · exact nn a m

theorem premium_nn (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (p : List (V × Rat)) (a : Ball V) :
    0 ≤ premium d pool se s t o p a := by
  have := link_positive d pool se s t o a
  have := diameter_nonneg d (cell d pool se t a)
  have : 0 ≤ crossFees d se s t o (moves o (roadList o p)) a := nn_sum (fun _ _ => repair_positive ..)
  unfold premium allowance;grind

theorem zero_price_ok (b : Route.Tariff) (h : b.Trusted) (e : b.trip=0) (early : Prop) :
    b.PriceOK early 0 0 := by
  have t := h.fixed_ok early
  rw [show b.top=0 by unfold Route.Tariff.top;grind] at t
  exact t

end OnlineRTSP.Geo
