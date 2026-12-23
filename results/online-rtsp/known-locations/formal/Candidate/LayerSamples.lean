import Candidate.GrowthScan
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {g : Graph V}

def samples (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :=
  ((List.range (allotment pool se)).map (atStep d pool se s T)).filter
    fun r => decide (0 < delay d pool se r T)

theorem chosen_iff :
    t ∈ samples d pool se s endTime ↔
      (∃ k, k < allotment pool se ∧ atStep d pool se s endTime k=t) ∧
      0<delay d pool se t endTime := by
  simp [samples,List.mem_map]

theorem sample_spec (e : Basis pool se) (h : Valid d se s) (le : s.time ≤ endTime)
    (m : t ∈ samples d pool se s endTime) :
    Valid d se t ∧ Separate d se t ∧ Later se s t ∧ Later se t (reach d pool se s endTime) ∧
      t.time < endTime := by
  obtain ⟨⟨k,small,rfl⟩,p⟩ := chosen_iff.mp m
  have ⟨v,y,_,_⟩ := stage_at e h le k
  have bound := delay_limit d pool se (atStep d pool se s endTime k) endTime
  exact ⟨v,delay_clear e p,y,chain_time e h le (Nat.le_of_lt small),by grind⟩

theorem sample_exists (e : Basis pool se) (h : Valid d se s) (lt : s.time < endTime) :
    (samples d pool se s endTime).isEmpty=false := by
  have le := Rat.le_of_lt lt
  by_cases z : (samples d pool se s endTime).isEmpty=true
  · have empty := List.isEmpty_iff.mp z
    have p (k : Nat) (b : k ≤ allotment pool se) : (atStep d pool se s endTime k).time=s.time := by
      induction k with
      | zero => rfl
      | succ k ih =>
        obtain ⟨v,_,l,_⟩ := stage_at e h le k
        have a := delay_pos e d l
        have q : delay d pool se (atStep d pool se s endTime k) endTime=0 := by
          by_cases good : 0<delay d pool se (atStep d pool se s endTime k) endTime
          · have m := chosen_iff.mpr ⟨⟨k,b,rfl⟩,good⟩
            rw [empty] at m;contradiction
          · grind
        rw [step_next,(tick_facts e v l).2.2.1,q,Rat.add_zero,ih (by omega)]
    have v := p _ (Nat.le_refl _)
    have q := (reach_done e h le).2.2
    unfold reach at q;grind
  · exact Bool.eq_false_iff.mpr z

def least {X : Type} (cost : X → Rat) (fallback : X) (l : List X) :=
  cheapest cost (l.headD fallback) l

theorem least_mem {X : Type} (cost : X → Rat) (fallback : X) {l : List X}
    (m : l.isEmpty=false) : least cost fallback l ∈ l := by
  have v := cheapest_mem cost (l.headD fallback) l
  rcases List.mem_cons.mp v with e|a
  · unfold least;rw [e];cases l with
    | nil => contradiction
    | cons x l => exact .head _
  · exact a

theorem least_le {X : Type} (cost : X → Rat) (fallback : X) {l : List X} {x : X}
    (m : x ∈ l) : cost (least cost fallback l) ≤ cost x :=
  cheapest_le _ _ _ (.tail _ m)

theorem sample_offer (e : Basis pool se) (h : Valid d se s) (loc : Local pool g)
    (right : endTime=2*s.time) :
    ∃ t ∈ samples d pool se s endTime,
      charges d pool se g t ≤ 4*(bankSum d se g (reach d pool se s endTime)-bankSum d se g s) := by
  have pos := h.time
  have lt : s.time < endTime := by grind
  let w := charges d pool se g
  let t := least w s (samples d pool se s endTime)
  have m := sample_exists e h lt
  have le := Rat.le_of_lt lt
  refine ⟨t,least_mem w s m,?_⟩
  have q := summed e h le loc (by grind : 0 ≤ s.time) (by grind)
    (allotment pool se) (w t) (fun j a p => least_le w s (chosen_iff.mpr ⟨⟨j,a,rfl⟩,p⟩))
  have pay : ((reach d pool se s endTime).time-s.time)*w t ≤
      4*s.time*(bankSum d se g (reach d pool se s endTime)-bankSum d se g s) := q
  rw [(reach_done e h le).2.2] at pay
  apply Rat.le_of_mul_le_mul_left _ (by grind : 0<s.time)
  rw [show endTime-s.time=s.time by grind,Rat.mul_comm 4 s.time,Rat.mul_assoc] at pay
  exact pay

end OnlineRTSP.Geo
