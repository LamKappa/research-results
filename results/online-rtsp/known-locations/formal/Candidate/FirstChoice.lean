import Candidate.FirstPayment
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}


theorem play_one (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time) (hit : a ∈ labelList se t)
    (nn : 0 ≤ q) (lim : q ≤ 1/5) :
    VisitTerms d (center d se t o a) (firstRing d pool se t o a) r time q
      (muAt d pool se t a) (chargeTarget d pool se s t o p time a q) (readyNow d pool se t a r time)
      (playFirst d pool se s t o a r time q) := by
  let c := center d se t o a
  let μ := muAt d pool se t a
  let l := firstRing d pool se t o a
  let B := spareFor d pool se t a q
  let R := via d c c l
  let Z := chargeTarget d pool se s t o p time a q
  let z := choiceAt d pool se s t o a r time l q B
  have m0 : 0 ≤ μ := Price.nonnegative all (h.nd.filter _) _
  have y0 : 0 ≤ younger d se t o p time a := nn_sum (fun _ _ => internal_positive ..)
  obtain ⟨_,jobs,sub,apart,low,high⟩ := ring_valid h all hit
  change μ ≤ R at low
  change R ≤ 3/2*μ at high
  have b0 : 0 ≤ B := by have := Rat.mul_nonneg nn m0;change 0 ≤ 3/2*q*μ;grind
  have price : R*q ≤ B := by
    have := Rat.mul_le_mul_of_nonneg_right high nn
    change R*q ≤ 3/2*q*μ;grind
  have act := best_actual (eligible_at h hit jobs sub apart) all h.nd nn price (laterThan r time)
  dsimp only [playFirst]
  split
  · rename_i ok
    obtain ⟨d1,d2,d3⟩ := face_discount m0 y0 (premium_nn d pool se s t o p a)
      (premium_floor h all clock hit) low high nn lim
    have z0 : via d c c []=0 := by rw [via_nil,d.diag]
    have t : overTime d c B l+q*μ/2 ≤ Z := d3
    have w : overTime d c B l ≤ 3/2*μ := d1
    refine ⟨cover_when_ready h all hit ok,?_,?_,?_,fun _ => rfl⟩
    · change overTime d c B l+via d c c [] ≤ 3/2*μ;rw [z0,Rat.add_zero];exact w
    · rw [ite_eq_left ok];exact d2
    · rw [ite_eq_left ok];change overTime d c B l+via d c c []+q*μ/2 ≤ Z
      rw [z0,Rat.add_zero];exact t
  · rename_i no
    have cmp : Excursion.outlay d c B z ≤ Z ∨ R ≤ Z := by
      by_cases live : 0 < R
      · exact .inl (h.trial all clock pos hit jobs sub apart nn (by grind) live price).2
      · have z0 : 0 ≤ Z := target_positive _ _ _ _ _ _ _ _ nn lim all h.nd
        right;grind
    exact partial_payment no act high b0 cmp

end OnlineRTSP.Geo
