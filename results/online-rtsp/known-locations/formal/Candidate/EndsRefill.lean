import Candidate.MinRefill
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}


def completeNow (d : Space V) (o : V) (pool live left : List V) :=
  (aboard live left,Stored.travel pool live o d)

theorem live_rest (u : Rest o pool live left) :
    (live.erase o).Perm (awaiting live left left) := by
  apply (List.perm_ext_iff_of_nodup (u.unique.erase o) (u.simple.filter _)).mpr
  intro x
  change x ∈ live.erase o ↔ x ∈ awaiting live left left
  rw [u.unique.mem_erase_iff,awaiting_iff,aboard_iff]
  have k := u.apart
  have w : x ∈ live → x ∈ o::left := fun m => u.jobs m
  simp only [List.mem_cons] at w;grind

theorem full_bound (u : Rest o pool live left) (d : Space V) :
    (aboard live left++(completeNow d o pool live left).2).Perm left ∧
    via d o o (completeNow d o pool live left).1 ≤ via d o o left ∧
    via d o o (completeNow d o pool live left).2 ≤ 3/2*Price.mu pool live d := by
  have h : (left++[]).Perm left := by rw [List.append_nil]
  have given := (holder u h).2.2
  obtain ⟨n,_,price,_⟩ := Price.prices_for_tour u.full u.distinct u.unique u.center d
  exact ⟨((n.trans (live_rest u)).append_left _).trans given,
    via_subsequence _ _ _ List.filter_sublist,price⟩

theorem charge_floor (nn : 0 ≤ q) (kind : Bool) :
    0 ≤ factor kind q ∧ q ≤ factor kind q ∧
    (q ≤ 1 → factor kind q ≤ 2) := by
  cases kind <;> simp only [factor,ite_true,ite_false,Bool.false_eq_true] <;> grind

def offer (d : Space V) (kind : Bool) (o : V) (pool live left : List V) (q : Rat) :=
  if q=0 then ([],left)
  else if q=1 then completeNow d o pool live left
  else if via d o o left=0 then ([],left)
  else choose d kind o pool live left q

theorem no_action (u : Rest o pool live left) (nn : 0 ≤ q) (kind : Bool)
    (zero : q=0 ∨ via d o o left=0) (vs : List V) :
    Split d o pool vs live left kind q ([],left) := by
  have a := Rat.mul_nonneg (charge_floor nn kind).1 (nonneg_price u d)
  have e := Geo.diameter_nonneg d vs
  have z : via d o o left*q=0 := by
    rcases zero with t|t
    · rw [t,Rat.mul_zero]
    · rw [t,Rat.zero_mul]
  refine ⟨.refl _,by simp,?_,?_⟩
  · dsimp only;rw [via_nil,d.diag,z];grind
  · dsimp only;grind

theorem price_offer (u : Rest o pool live left) (d : Space V)
    (nn : 0 ≤ q) (lim : q ≤ 1) (kind : Bool) (root : o ∈ vs) (all : left ⊆ vs) :
    Split d o pool vs live left kind q (offer d kind o pool live left q) := by
  unfold offer
  split
  · exact no_action u nn _ (.inl (by assumption)) _
  split
  · rename_i one
    have f : 3/2 ≤ factor kind 1 := by cases kind <;> decide +kernel
    have y := Rat.mul_le_mul_of_nonneg_right f (nonneg_price u d)
    have := Geo.diameter_nonneg d vs
    obtain ⟨ord,p,r⟩ := full_bound u d
    subst q
    refine ⟨ord,fun _ m => (aboard_iff.mp m).2,by grind,by grind⟩
  split
  · exact no_action u nn _ (.inr (by assumption)) _
  · exact minimize u (by have := Route.via_pos d o o left;grind) nn lim kind root all

theorem limited_cost (u : Rest o pool live left) (d : Space V) :
    Price.mu pool live d ≤ via d o o left :=
  Price.below_walk u.full d u.unique u.center (Route.via_endpoint ..)
    (fun _ m => List.mem_append_left [o] (u.jobs m))

end OnlineRTSP.Refill
