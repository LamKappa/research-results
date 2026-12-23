import Candidate.OptionalFirst
namespace OnlineRTSP.Route
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {o : V} {X line a b : List V}
    {m : V → Rat} {rate C : Rat} {spec : Accuracy} {z : Plan V}


def removed (X : List V) (o : V) (m : V → Rat) (a b : List V) :=
  sumOn X (fun x => if x ∈ o::a ∧ x ∉ o::b then m x else 0)

theorem omitted_nonneg (nn : ∀ x ∈ X, 0 ≤ m x) (o : V) (a : List V) : 0 ≤ omitted X o m a := by
  apply nn_sum
  intro x h;split
  · exact Rat.le_refl
  · exact nn _ h

theorem cost_missed (nn : ∀ x ∈ X, 0 ≤ m x) (o : V) (a b : List V) :
    omitted X o m b ≤ omitted X o m a+removed X o m a b := by
  unfold omitted removed
  rw [← sumOn_add]
  apply sumOn_mono
  intro x hx;have := nn _ hx
  split <;> grind

theorem best_prize (sparse : Geo.Light d X spec.K) (nd : X.Nodup)
    (accuracy : spec.eps=pairTolerance) (near : (o::line).Perm X)
    (small : via d o o line ≤ 45/100) (nn : ∀ x ∈ X, 0 ≤ m x) (price : 0 ≤ rate)
    (base : 1 ≤ (1+6*Geo.tau)*C)
    (endA : endpoint o a=o) (inside : a ⊆ X) (weak : length d o a ≤ via d o o line) :
    firstCost d X o m rate (firstPass d X o m rate spec line) ≤
      firstCost d X o m rate a+trackSlack*C := by
  have good := closed_pair near endA inside
  have pos : 0 ≤ C := by
    have e : 0 < 1+6*Geo.tau := by have := Geo.tau_pos;grind
    apply Rat.le_of_mul_le_mul_left _ e;rw [Rat.mul_zero];grind
  have half := Rat.mul_le_mul_of_nonneg_right
    (show 1+6*Geo.tau ≤ 2 by decide +kernel) pos
  have limit : work d (joined o o a (line++[o])) ≤ 2*C := by
    rw [(joined_prices ..).2.2]
    change length d o a+via d o o line ≤ 2*C;grind
  obtain ⟨z,hit,law,cost,earned⟩ := reward_offer sparse nd accuracy
    (Geo.via_bound near (fun _ e => e) small)
    (fun x m => Rat.mul_nonneg price (nn _ m)) good limit base
  obtain ⟨_,_,fee,v,eq⟩ := closed_first (d:=d) law
  have seen : firstRoad z ∈ firstMenu d X o m rate spec := List.mem_map.mpr ⟨z,hit,rfl⟩
  have s := cheapest_le (firstCost d X o m rate) (line++[o]) _ (.tail _ seen)
  have cap := cost true
  rw [fee,(joined_prices ..).1] at cap
  rw [eq] at earned
  have t := omitted_payment X o m (firstRoad z) v rate
  have c := omitted_payment X o m a (line++[o]) rate
  unfold firstPass firstCost at *;grind

theorem first_shortcut (sparse : Geo.Light d X spec.K) (nd : X.Nodup)
    (accuracy : spec.eps=pairTolerance) (near : (o::line).Perm X)
    (small : via d o o line ≤ 45/100) (nn : ∀ x ∈ X, 0 ≤ m x) (price : 0 ≤ rate)
    (base : 1 ≤ (1+6*Geo.tau)*C)
    (endA : endpoint o a=o) (inside : a ⊆ X) :
    let walk := firstPass d X o m rate spec line
    length d o walk ≤ length d o a + rate*removed X o m walk a+trackSlack*C := by
  let walk := firstPass d X o m rate spec line
  have diff := Rat.mul_le_mul_of_nonneg_left (cost_missed nn o walk a) price
  have charge := Rat.mul_nonneg price (omitted_nonneg nn o a)
  have cap := (first_valid (d:=d) (spec:=spec) (m:=m) (rate:=rate) nd near).2.2
  have pos : 0 ≤ C := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < 1+6*Geo.tau by have := Geo.tau_pos;grind)
    rw [Rat.mul_zero];grind
  have e := Rat.mul_nonneg (show 0 ≤ trackSlack by decide +kernel) pos
  have v : firstCost d X o m rate walk ≤ firstCost d X o m rate a+trackSlack*C := by
    by_cases q : length d o a ≤ via d o o line
    · exact best_prize sparse nd accuracy near small nn price base endA inside q
    · change firstCost d X o m rate walk ≤ _ at cap
      unfold firstCost at cap ⊢;grind
  change length d o walk ≤ length d o a+rate*removed X o m walk a+trackSlack*C
  unfold firstCost at v;grind

end OnlineRTSP.Route
