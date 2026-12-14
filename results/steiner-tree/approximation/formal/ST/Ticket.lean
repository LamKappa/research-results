import ST.Attain
/-! A top-down automaton and a bottom-up choice. On a *fixed* oriented
input, a ticket is an average over its future labels, not an average
over orientations conditioned on a set of marks. -/
namespace ST
open Law Local

def Wait (d k : ℕ) : Phase → Prop
  | .two | .three2 => 1≤d → k=1
  | .three1 => 2≤d → k=2
  | _ => True

structure Correct (d k : ℕ) (z : Decision) : Prop where
  positive : 1≤d → 1≤k
  wait : Wait d k z.phase
  block : z.chosen ≠ 0 → z.phase = .no2
  exact : 3≤d → z.chosen ≠ 0 → z.chosen=k

theorem Correct.initial (p : Phase) : Correct 0 0 (Phase.idle p) := by
  cases p <;> constructor <;> simp [Wait,Phase.idle]

variable {d k : ℕ} {z z' : Decision} {w : Rates}

theorem Correct.left (h : Correct d k z) (t : z' ∈ Phase.after w z.phase true) :
    Correct (d+1) (k+1) z' := by
  obtain ⟨j,_,rfl⟩ := Law.mem_map.mp t
  have g := h.wait
  cases p : z.phase <;> rw [p] at g <;> constructor <;>
    simp [Phase.read,Phase.hit,Phase.idle,Phase.pick,Wait] at g ⊢ <;> omega

theorem Correct.right (_h : Correct d k z) (t : z' ∈ Phase.after w z.phase false) :
    Correct (d+1) 1 z' := by
  obtain ⟨j,_,rfl⟩ := Law.mem_map.mp t
  cases p : z.phase <;> simp only [Phase.read,Bool.false_eq_true,ite_false,Phase.miss,Phase.reset] <;>
    (try split_ifs) <;> constructor <;> simp [Phase.idle,Phase.pick,Wait]

theorem after_no2 {b : Bool} (t : z' ∈ Phase.after w .no2 b) :
    z' = Phase.idle .no1 := by
  obtain ⟨j,_,rfl⟩ := Law.mem_map.mp t
  cases b <;> rfl

theorem after_no1 {b : Bool} (t : z' ∈ Phase.after w .no1 b) :
    z' = Phase.idle .free := by
  obtain ⟨j,_,rfl⟩ := Law.mem_map.mp t
  cases b <;> rfl

def Loose (z : Decision) := z.chosen = 0 ∧
  (z.phase = .free ∨ z.phase = .no1 ∨ z.phase = .no2)

theorem Loose.left (l : Loose z) (t : z' ∈ Phase.after w z.phase true) : Loose z' := by
  obtain ⟨j,_,rfl⟩ := Law.mem_map.mp t
  rcases l.2 with e|e|e <;> simp [Loose,e,Phase.read,Phase.hit,Phase.idle]

namespace Branch
variable {V : Type}

noncomputable def prize (w : Fan) (d i : ℕ) := if 3≤d ∧ i≠0 then w.win i else 0

noncomputable def ticket : Branch V → ℕ → Decision → ℝ
  | .leaf _,_,_ => 0
  | .node _ _ l a r b,d,z =>
    prize (fan l a r b) d z.chosen +
      (Phase.after rates z.phase true).avg (l.ticket (d+1)) +
      (Phase.after rates z.phase false).avg (r.ticket (d+1))

structure Earns (t u : Branch V) (d k : ℕ) (z : Decision) : Prop where
  same : t.Similar u
  legal : u.Legal
  root : ∀ i j, u.label=.discount i j → 3≤d ∧ k=1
  kept : Loose z → u.clear ∧ u.spine = t.spine
  two : z = Phase.idle .no1 → u.ready ∧ ∀ a, u.wing a = t.wing a
  earns : u.score k ≤ t.score k - t.ticket d z

theorem Earns.safe {t u : Branch V} (e : Earns t u (d+1) (k+1) z') (h : Correct d k z) :
    u.Safe := by
  intro i j hij
  obtain ⟨a,b⟩ := e.root i j hij
  have := h.positive;omega

theorem obtain_ge {α : Type} (p : Law α) (f : α → ℝ) :
    ∃ x ∈ p, p.avg f ≤ f x := by
  obtain ⟨x,h,u⟩ := p.obtain_le (fun x => (-1)*f x)
  rw [Law.avg_mul] at u
  exact ⟨x,h,by linarith⟩
end Branch
end ST
