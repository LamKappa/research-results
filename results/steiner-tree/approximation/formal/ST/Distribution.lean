import ST.Chance
/-! Marginalization of the finite process. No assertion of independence
between the marks of two different vertices is used. -/
namespace ST.Phase
open Law Local
noncomputable section

def fresh (F : Decision → ℝ) : ℝ := measure rates fun p => (advance rates p).avg F

theorem measure_add (w : Rates) (F G : Phase → ℝ) :
    measure w (fun p => F p + G p) = measure w F + measure w G := by
  unfold measure;ring

theorem measure_half (w : Rates) (F : Phase → ℝ) :
    measure w (fun p => F p/2) = measure w F / 2 := by
  unfold measure;ring

theorem fresh_add (F G : Decision → ℝ) :
    fresh (fun z => F z + G z) = fresh F + fresh G := by
  simp only [fresh,avg_add,measure_add]

theorem fresh_0 : fresh (fun _ => 0) = 0 := by simp [fresh,measure]

theorem fresh_const (x : ℝ) : fresh (fun _ => x) = x := by
  simp only [fresh,avg_const,measure]
  have h := mass rates
  unfold measure at h
  linear_combination x*h

theorem fresh_selected (w : Fan) (d : ℕ) :
    fresh (fun z => Branch.prize w d z.chosen) =
      if 3≤d then rates.r*w.win 1 + rates.t*w.win 3 else 0 := by
  rw [fresh,selected rates (Branch.prize w d) (by simp [Branch.prize])]
  have s0 : rates.s=0 := rfl
  by_cases a : 3≤d <;> simp [Branch.prize,s0,a]

theorem fresh_child (f : Decision → ℝ) :
    (fresh (fun z => (after rates z.phase true).avg f) +
     fresh (fun z => (after rates z.phase false).avg f))/2 = fresh f := by
  unfold fresh
  rw [stationary rates (fun p => (after rates p true).avg f),
    stationary rates (fun p => (after rates p false).avg f),←measure_add,←measure_half]
  simp only [advance,avg_bind,avg_bit]

theorem exists_phase (w : Rates) (f : Phase → ℝ) : ∃ p, measure w f ≤ f p := by
  let all : Finset Phase := {.free,.no1,.no2,.two,.three2,.three1}
  have every (p : Phase) : p ∈ all := by cases p <;> simp [all]
  obtain ⟨p,_,high⟩ := Finset.exists_max_image all f ⟨_, every .free⟩
  refine ⟨p,?_⟩
  have eq : measure w (fun _ => f p) = f p := by
    have h := mass w
    unfold measure at *
    linear_combination f p*h
  refine le_trans ?_ eq.le
  have m (x) (t : ℝ) (n : 0≤t) := mul_le_mul_of_nonneg_left (high x (every x)) n
  unfold measure
  have r := w.a_nonneg
  have s := w.s0
  have t := w.t0
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (m _ _ (by positivity))
    (m _ _ r)) (m _ _ r)) (m _ _ (by positivity))) (m _ _ (by positivity)))
      (m _ _ (by positivity))

theorem exists_choice (f : Decision → ℝ) : ∃ z, fresh f ≤ f z := by
  obtain ⟨p,e⟩ := exists_phase rates (fun p => (advance rates p).avg f)
  obtain ⟨z,_,q⟩ := Branch.obtain_ge (advance rates p) f
  exact ⟨z,e.trans q⟩

end
end ST.Phase
namespace ST.Branch
open Law Local Phase
noncomputable section
variable {V : Type}

def worth (w : Fan) := rates.r*w.win 1 + rates.t*w.win 3

def current (d : ℕ) (w : Fan) := if 3≤d then worth w else 0

def promise (t : Branch V) (d : ℕ) := fresh (t.ticket d)

theorem promise_pair (v : V) (m l a r b d) :
    (promise (node v m l a r b) d + promise (node v m r b l a) d)/2 =
    promise l (d+1) + promise r (d+1) + pairValue a b (current d) l r := by
  unfold promise
  conv_lhs =>
    lhs
    lhs
    arg 1
    ext z
    rw [ticket]
  conv_lhs =>
    lhs
    rhs
    arg 1
    ext z
    rw [ticket]
  simp only [pairValue,fresh_add,fresh_selected,current,worth]
  linarith [fresh_child (l.ticket (d+1)),fresh_child (r.ticket (d+1))]

theorem start (t : Branch V) (p : t.Pos) (h : t.raw) :
    ∃ u, t.Similar u ∧ u.Legal ∧ u.Safe ∧
      u.score 0 ≤ t.score 0 - promise t 0 := by
  obtain ⟨z,hz⟩ := exists_choice (t.ticket 0)
  obtain ⟨u,e⟩ := joint t p h _ (Correct.initial z.phase)
  have eq : t.ticket 0 (Phase.idle z.phase) = t.ticket 0 z := by
    cases t
    · rfl
    simp [ticket,prize,Phase.idle]
  exact ⟨u,e.same,e.legal,fun i j a => (by have := (e.root i j a).1;omega),
    e.earns.trans (by rw [eq,promise];linarith)⟩
end
end ST.Branch
