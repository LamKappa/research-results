import Candidate.LayerBill
namespace OnlineRTSP.Geo
open Network Bit
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {g : Graph V}

def allotment (pool : List V) (se : List (Ball V)) := se.length+se.length*pool.length+1

def atStep (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V)
    (T : Rat) (j : Nat) :=
  repeatN (fun q => tick d pool se q T) s j

def reach (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :=
  atStep d pool se s T (allotment pool se)

theorem maximum_events (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) :
    remaining d pool se s < allotment pool se := by
  have cap : (outside d pool se s).length ≤ (cart se pool).length := List.length_filter_le _ _
  have label : (labelList se s).length ≤ se.length := List.length_filter_le _ _
  rw [cart_length] at cap
  unfold remaining allotment;omega

theorem step_next (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V)
    (T : Rat) (j : Nat) :
    atStep d pool se s T (j+1)=tick d pool se (atStep d pool se s T j) T := rfl

theorem stage_at (e : Basis pool se) (h : Valid d se s) (le : s.time ≤ endTime) (j : Nat) :
    let t := atStep d pool se s endTime j
    Valid d se t ∧ Later se s t ∧ t.time ≤ endTime ∧
      (t.time=endTime ∨ remaining d pool se t+j ≤ remaining d pool se s) := by
  induction j with
  | zero => exact ⟨h,Later.refl ..,le,.inr (Nat.le_refl _)⟩
  | succ j ih =>
    have ⟨v,x,_,y,_⟩ := tick_facts e ih.1 ih.2.2.1
    refine ⟨v,ih.2.1.trans x,y,?_⟩
    have data := ih.2.2.2
    rw [step_next]
    rcases step_decreases e ih.1 ih.2.2.1 with a|b
    · exact .inl a
    · rcases data with done|left
      · have := x.time;left;grind
      · right;omega

theorem chain_time (e : Basis pool se) (h : Valid d se s) (le : s.time ≤ endTime)
    {j k : Nat} (p : j ≤ k) :
    Later se (atStep d pool se s endTime j) (atStep d pool se s endTime k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le p
  have ⟨valid,_,ub,_⟩ := stage_at e h le j
  unfold atStep
  rw [repeat_add]
  exact (stage_at e valid ub m).2.1

theorem reach_done (e : Basis pool se) (h : Valid d se s) (le : s.time ≤ endTime) :
    Valid d se (reach d pool se s endTime) ∧ Later se s (reach d pool se s endTime) ∧
      (reach d pool se s endTime).time = endTime := by
  have t := stage_at e h le (allotment pool se)
  exact ⟨t.1,t.2.1,t.2.2.2.resolve_right (by have := maximum_events d pool se s;omega)⟩

theorem summed (e : Basis pool se) (h : Valid d se s) (le : s.time ≤ endTime)
    (loc : Local pool g) {lo : Rat} (base : 0 ≤ lo) (upper : endTime ≤ 2*lo) (k : Nat)
    (q : Rat)
    (small : ∀ j, j<k →
      let t := atStep d pool se s endTime j
      0<delay d pool se t endTime → q ≤ charges d pool se g t) :
    let t := atStep d pool se s endTime k
    (t.time-s.time)*q ≤ 4*lo*(bankSum d se g t - bankSum d se g s) := by
  induction k with
  | zero =>
    change (s.time-s.time)*q ≤ 4*lo*(bankSum d se g s - bankSum d se g s)
    grind
  | succ k ih =>
    let t := atStep d pool se s endTime k
    have y := ih (fun j hk => small j (by omega))
    obtain ⟨v,_,u,_⟩ := stage_at e h le k
    have z := event_bill e v loc u base upper
    have p := delay_pos e d u
    have w : delay d pool se t endTime*q ≤
        delay d pool se t endTime*charges d pool se g t := by
      by_cases a : 0<delay d pool se t endTime
      · exact Rat.mul_le_mul_of_nonneg_left (small k (by omega) a) p
      · have m : delay d pool se t endTime=0 := by unfold t at *;grind
        rw [m,Rat.zero_mul,Rat.zero_mul];exact Rat.le_refl
    have h' := (tick_facts e v u).2.2.1
    dsimp only at y ⊢
    rw [step_next,h']
    unfold t at w;grind

end OnlineRTSP.Geo
