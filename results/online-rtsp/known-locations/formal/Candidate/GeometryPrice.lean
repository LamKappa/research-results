import Candidate.GroupSums
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}

variable {line : List V}

def Near (d : Space V) (targets : List V) (o : V) (line : List V) :=
  (o::line).Perm targets ∧ ∀ loop, (o::loop).Perm targets →
    via d o o line ≤ (1+tau)*via d o o loop

def theta := 2/(ratio-1)
theorem tau_pos : 0 < tau := by decide +kernel
theorem theta_pos : 0 < theta := by decide +kernel
theorem tiny_pos : 0 < tiny := by decide +kernel
theorem theta_cap : 4*theta ≤ tau := by decide +kernel
theorem both_cap : 2*theta+2*tiny ≤ tau := by decide +kernel

theorem shortcut_price {targets : List V} (d : Space V) (root : o ∈ targets) (nd : targets.Nodup)
    (sub : targets ⊆ o::l) (endAt : endpoint o l=o) :
    ∃ route, (o::route).Perm targets ∧ via d o o route ≤ length d o l := by
  have live : targets.erase o ⊆ l := by
    intro i m
    exact (List.mem_cons.mp (sub (List.mem_of_mem_erase m))).resolve_left
      (nd.mem_erase_iff.mp m).1
  obtain ⟨r,q⟩ := record_route d o o (nd.erase o) live endAt
  exact ⟨_,(r.cons o).trans (List.perm_cons_erase root).symm,q⟩

omit [DecidableEq V] in
theorem Near.apply_two {targets loop alt : List V}
    (q : Near d targets o line) {X Y : Rat}
    (l : (o::loop).Perm targets) (p : via d o o loop ≤ X)
    (r : (o::alt).Perm targets) (t : via d o o alt ≤ Y) :
    via d o o line ≤ X+tau*Y := by
  have u := q.2 _ l
  have v := q.2 _ r
  by_cases e : via d o o loop ≤ Y
  · have := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt tau_pos)
    grind
  · have := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt tau_pos)
    grind

def completeWalk (pool : List V) (o : V) (l : List V) :=
  pool ⊆ o::l ∧ o::l ⊆ pool ∧ endpoint o l=o

theorem Geometry.external_bound (h : Geometry d pool o se s t K)
    (closed : completeWalk pool o l) (near : Near d (backbone d pool se t o) o line) :
    via d o o line ≤ areaX d se t (moves o l) + crossing d se s t o (moves o l)
      + 2*linkSum d pool se s t o + tau*length d o l := by
  have home : o ∈ backbone d pool se t o := back_iff.mpr ⟨h.assembly.root,atRoot ..⟩
  obtain ⟨_,q,p⟩ := h.full_backbone (fun _ m => closed.2.1 (.tail _ m)) closed.1 closed.2.2
  obtain ⟨_,r,u⟩ := shortcut_price d home (h.nd.filter _)
    (fun i m => closed.1 (back_iff.mp m).1) closed.2.2
  have e := outside_total d se s t o (moves o l)
  exact near.apply_two q (Rat.le_trans p ((Rat.add_le_add_right).mpr e)) r u

theorem Geometry.crossing (h : Geometry d pool o se s t K)
    (closed : completeWalk pool o l) :
    Geo.crossing d se s t o (moves o l) ≤ 2*theta*length d o l := by
  have loc := moves_local (closed.2.1 (.head _)) (xs:=l) (fun _ m => closed.2.1 (.tail _ m))
  have z := crossing_limit h loc
  have q := (sum_outside d se t (moves o l)).2
  exact Rat.le_trans z (Rat.mul_le_mul_of_nonneg_left q (by
    change 0 ≤ 2*theta;have := theta_pos;grind))

theorem Geometry.total_bound (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (closed : completeWalk pool o l) (near : Near d (backbone d pool se t o) o line) :
    via d o o line + totalPrice d pool se t ≤ (1+6*tau)*length d o l := by
  have inCost := h.internal_sum all closed.1 closed.2.2
  have outCost := h.external_bound closed near
  have z := h.crossing closed
  have k := h.link o l closed.1 closed.2.1
  have base : 0 ≤ length d o l := nn_sum (fun _ _ => d.pos ..)
  have := Rat.mul_le_mul_of_nonneg_right theta_cap base
  grind

theorem Geometry.total_error (h : Geometry d pool o se s t K)
    (closed : completeWalk pool o l) :
    sumOn (labelList se t) (fun a => allowance d pool se s t o (moves o l) a+
      2*Geo.diameter d (cell d pool se t a)) ≤ 3*tau*length d o l := by
  have cap := h.diameter o l closed.1 closed.2.1
  have k := h.link o l closed.1 closed.2.1
  have base : 0 ≤ length d o l := nn_sum (fun _ _ => d.pos ..)
  have := Rat.mul_le_mul_of_nonneg_right both_cap base
  have := h.crossing closed
  rw [sumOn_add,sum_left,sum_cap h.assembly]
  unfold diamSum at cap;grind
end OnlineRTSP.Geo
