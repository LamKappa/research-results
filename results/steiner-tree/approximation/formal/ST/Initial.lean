import ST.Distribution
import ST.LP
/-! Unconditional low-price legal script on any finite binary tree
with nonnegative edge lengths. There is no height cutoff here. -/
namespace ST.Branch
open Local Law KSum
noncomputable section
variable {V : Type} {t l r : Branch V} {a b : ℝ}

def credit (w : Fan) := value w.rows rebateForm
def deviation (k : ℕ) (w : Fan) := value w.rows (offer k 0)

theorem adjusted {w : Fan} (h : w.Good) :
    credit w ≤ worth w + rates.r * deviation 1 w + rates.t * deviation 3 w := by
  unfold credit worth deviation
  linarith [Fan.certified h]

theorem adjusted_pair (p : l.Pos) (ha : 0≤a) (q : r.Pos) (hb : 0≤b) :
    pairValue a b credit l r ≤ pairValue a b worth l r +
      rates.r * pairValue a b (deviation 1) l r + rates.t * pairValue a b (deviation 3) l r := by
  unfold pairValue
  linarith [adjusted (p.window ha q hb),adjusted (q.window hb p ha)]

theorem projected (p : l.Pos) (ha : 0≤a) (q : r.Pos) (hb : 0≤b) (v : V) (m : Mark) :
    (node v m l a r b).weight coef ≤
      l.toss.avg (fun s => r.toss.avg (pairValue a b worth s)) := by
  have h := l.toss.mono (f:=fun s => r.toss.avg (pairValue a b credit s))
    (g:=fun s => r.toss.avg (fun t => pairValue a b worth s t +
      rates.r * pairValue a b (deviation 1) s t + rates.t * pairValue a b (deviation 3) s t))
    (fun s hs => r.toss.mono fun t ht =>
      adjusted_pair ((sample hs).1.pos p) ha ((sample ht).1.pos q) hb)
  have e (k) : l.toss.avg (fun s => r.toss.avg (pairValue a b (deviation k) s)) = 0 :=
    avg_center p ha q hb k
  simp only [avg_add,avg_mul,e,mul_zero,add_zero] at h
  rw [weight,←credit_avg]
  exact h

def grant (d i : ℕ) := if 3≤d then coef i else 0
def received (d n : ℕ) := earned (min n (d+n-3))

theorem received_next (d n : ℕ) :
    received d (n+1) = received (d+1) n + grant d (n+1) := by
  by_cases a : 3≤d
  · rw [received,received,min_eq_left (by omega),min_eq_left (by omega),
      earned_step,grant,ite_eq_left a,coef,show n+1-2=n-1 by omega]
  rw [received,received,grant,ite_eq_right a,add_zero,
    show min (n+1) (d+(n+1)-3) = min n (d+1+n-3) by omega]

theorem grant_le {v : V} {m} (h : (node v m l a r b).Pos) (d : ℕ) :
    (node v m l a r b).weight (grant d) ≤
      l.toss.avg (fun s => r.toss.avg (pairValue a b (current d) s)) := by
  by_cases t : 3≤d
  · rw [show grant d=coef by funext;exact ite_eq_left t,show current d=worth by funext;exact ite_eq_left t]
    exact projected h.1 h.2.1 h.2.2.1 h.2.2.2 _ _
  rw [show grant d=(fun _ => 0) by funext;exact ite_eq_right t,show current d=(fun _ => 0) by funext;exact ite_eq_right t]
  unfold pairValue
  simp [weight_zero]

theorem expect (p : t.Pos) (d : ℕ) :
    t.weight (received d) ≤ t.toss.avg (fun u => promise u d) := by
  induction t generalizing d with
  | leaf => simp [weight,toss,promise,show ∀ x : V, ticket (leaf x) d = fun _ => 0 from fun _ => rfl,
      Phase.fresh_0]
  | node v m l a r b il ir =>
    have recu : (node v m l a r b).weight (received d) =
        l.weight (received (d+1)) + r.weight (received (d+1)) +
          (node v m l a r b).weight (grant d) := by
      rw [weight,weight]
      have ze : received (d+1) 0 = 0 := by simp [received,earned,paid]
      simp only [received_next,weight_sum,ze]
      ring
    rw [recu,avg_toss]
    simp only [promise_pair,avg_add,avg_const]
    exact add_le_add (add_le_add (il p.1 (d+1)) (ir p.2.2.1 (d+1))) (grant_le p d)

def cost : Branch V → ℝ
  | .leaf _ => 0
  | .node _ _ l a r b => l.cost + a + r.cost + b

theorem cost_bound (t : Branch V) (x : ℝ) : t.weight (fun _ => x) = x*t.cost := by
  induction t with
  | leaf => simp [weight,cost]
  | node _ _ _ _ _ _ il ir => rw [weight,il,ir,cost];ring

theorem initial (p : t.Pos) :
    ∃ u : Branch V, t.Similar u ∧ u.Legal ∧ u.Safe ∧ u.score 0 ≤ baseRate*t.cost := by
  obtain ⟨v,hv,z⟩ := t.toss.obtain_le (fun u => u.score 0 - promise u 0)
  obtain ⟨eq,h⟩ := sample hv
  obtain ⟨u,e,g,f,paid⟩ := start v (eq.pos p) h
  refine ⟨u,eq.trans e,g,f,paid.trans (z.trans ?_)⟩
  rw [avg_sub,harmonic_avg]
  apply le_trans (sub_le_sub_left (expect p 0) _)
  rw [←weight_minus,←cost_bound]
  apply p.le
  intro n _
  rw [harmonic,Nat.zero_add,sub_self,mul_zero,add_zero,received,
    Nat.zero_add,min_eq_right (by omega : n-3≤n)]
  exact at_depth n

end
end ST.Branch
