import ST.Branch
/-! Attainment *after* any changes below the window. Costs off the four
spines are identical in both alternatives and need not be independent. -/
namespace ST.Branch
open KSum Local
variable {V : Type} {t l r : Branch V} {a b : ℝ}
noncomputable section

theorem wing_on (t : Branch V) (p) : (t.wing p).on = t.spine := by cases t <;> rfl

theorem clear.vary (h : t.clear) (m k : ℕ) :
    t.score m - t.score k = run t.spine (fun n => H (m+(n+1)) - H (k+(n+1))) := by
  induction t generalizing m k with
  | leaf => simp [score,spine,run]
  | node v t l a r b ih _ =>
    rw [h.1,ordinary_score,ordinary_score,spine,run]
    have e := ih h.2 (m+1) (k+1)
    have j (x n : ℕ) : x+1+(n+1)=x+(n+1+1) := by omega
    have eq : (fun n => H (m+1+(n+1)) - H (k+1+(n+1))) =
        (fun n => H (m+(n+1+1)) - H (k+(n+1+1))) := by
      funext n;rw [j m n, j k n]
    rw [eq] at e
    linarith

theorem clear.price (h : t.clear) (k : ℕ) :
    t.score (k+1) = t.score 0 + run t.spine (premium k) := by
  have u := h.vary (k+1) 0
  have e (n : ℕ) : k+1+(n+1)=n+2+k := by omega
  simp only [e,Nat.zero_add] at u
  unfold premium
  linarith

theorem ready.baseline (h : t.ready) (i : ℕ) : (t.turn i).score 0 = t.score 0 := by
  unfold Branch.turn
  split
  · rfl
  cases t with
  | leaf => rfl
  | node =>
    rw [flip,h.1,ordinary_score,ordinary_score,show H 1=1 by norm_num [H]];ring

def neutral (l : Branch V) (a : ℝ) (r : Branch V) (b : ℝ) :=
  l.score 0 + a + r.score 0 + b

theorem window_cost (v : V) (k) (m : Mark) (L : l.clear) (R : r.clear) (a b) :
    score (node v m l a r b) k = neutral l a r b + (fan l a r b).bill k m := by
  cases m with
  | ordinary =>
    rw [ordinary_score,Fan.bill,reg_price,L.price k,R.price 0]
    simp only [neutral,fan,wing_on]
    cases l <;> cases r <;> simp only [wing,spine] <;> ring
  | star =>
    rw [score,Fan.bill,star_price]
    simp only [Mark.leftLoad,Mark.rightLoad,Mark.rightHead,ite_true,Mark.gift,
      L.price (k+1),neutral,fan,wing_on,show H 2=3/2 by norm_num [H]]
    cases l <;> cases r <;> simp only [wing,spine] <;> ring
  | discount i j =>
    rw [score,Fan.bill,reg_price]
    simp only [Mark.leftLoad,Mark.rightLoad,Mark.rightHead,
      show Mark.discount i j ≠ .star by simp,ite_false,Mark.gift,
      L.price k,R.price 0,neutral,fan,wing_on,show H 1=1 by norm_num [H]]
    cases l <;> cases r <;> simp only [wing,spine] <;> ring

theorem wing_empty (h : ¬ t.Fork) (a) : (t.wing a).on = [] := by
  cases t
  · rfl
  exact (h trivial).elim

theorem realized (L : l.ready) (R : r.ready) (h : (fan l a r b).Good) (k : ℕ) (m : Mark)
    (ok : Mark.good k m) :
    ∃ n, allowed l r n ∧ (∀ i j, n=.discount i j → k=1) ∧
      (fan l a r b).bill k n ≤ (fan l a r b).bill k m := by
  cases m with
  | ordinary => exact ⟨.ordinary,trivial,by simp,le_rfl⟩
  | star =>
    by_cases z : r.Fork
    · exact ⟨.star,⟨L,R,z⟩,by simp,le_rfl⟩
    exact ⟨.ordinary,trivial,by simp,Fan.empty_off h (wing_empty z _) k⟩
  | discount i j =>
    by_cases z : l.Fork
    · exact ⟨.discount i j,⟨L,R,z,ok.2⟩,fun _ _ _ => ok.1,le_rfl⟩
    refine ⟨.ordinary,trivial,by simp,?_⟩
    rw [Fan.bill,Fan.bill,Fan.discount_empty h (wing_empty z _),sub_zero]

theorem put (v : V) (k : ℕ) (m : Mark) (ok : Mark.good k m)
    (L : l.ready) (R : r.ready) (fl : l.Legal) (fr : r.Legal) (h : (fan l a r b).Good) :
    ∃ u : Branch V, Similar (node v .ordinary l a r b) u ∧ u.Legal ∧
      (∀ i j, u.label=.discount i j → k=1) ∧
      u.score k ≤ neutral l a r b + (fan l a r b).bill k m := by
  obtain ⟨n,hn,t,e⟩ := realized L R h k m ok
  refine ⟨node v n l a r b,.node (similar _) (similar _),⟨fl,fr,L.clean.safe,hn⟩,t,?_⟩
  rw [window_cost _ _ _ L.clean R.clean]
  exact add_le_add_right e _

theorem rotate (v : V) (k i : ℕ) (m : Mark) (ok : Mark.good k m)
    (L : l.ready) (R : r.ready) (fl : l.Legal) (fr : r.Legal)
    (h : (node v .ordinary l a r b).Pos) :
    ∃ u : Branch V, Similar (node v .ordinary l a r b) u ∧ u.Legal ∧
      (∀ i j, u.label=.discount i j → k=1) ∧
      u.score k ≤ neutral l a r b + ((fan l a r b).orient i).bill k m := by
  have lc := fun k => (l.turn_similar k).pos h.1
  have rc := fun k => (r.turn_similar k).pos h.2.2.1
  unfold Fan.orient
  split
  · obtain ⟨u,q,g,f,x⟩ := put v k m ok (L.turn (i/2%2)) (R.turn (i%2))
      (fl.turn L _) (fr.turn R _) ((lc _).window h.2.1 (rc _) h.2.2.2)
    refine ⟨u,(Similar.node (l.turn_similar _) (r.turn_similar _)).trans q,g,f,?_⟩
    simp only [neutral,L.baseline,R.baseline,fan,turn_wing] at x
    exact x
  obtain ⟨u,q,g,f,x⟩ := put v k m ok (R.turn (i/2%2)) (L.turn (i%2))
    (fr.turn R _) (fl.turn L _) ((rc _).window h.2.2.2 (lc _) h.2.1)
  refine ⟨u,(Similar.swap (l.turn_similar _) (r.turn_similar _)).trans q,g,f,?_⟩
  simp only [neutral,L.baseline,R.baseline,fan,turn_wing] at x
  rw [neutral,show l.score 0+a+r.score 0+b=r.score 0+b+l.score 0+a by ring]
  exact x

theorem improve (v : V) (k : ℕ)
    (L : l.ready) (R : r.ready) (fl : l.Legal) (fr : r.Legal)
    (h : (node v .ordinary l a r b).Pos) :
    ∃ u : Branch V, Similar (node v .ordinary l a r b) u ∧ u.Legal ∧
      (∀ i j, u.label=.discount i j → k=1) ∧
      u.score k ≤ score (node v .ordinary l a r b) k - (fan l a r b).win k := by
  obtain ⟨i,_,m,t,e⟩ := (fan l a r b).attain k
  obtain ⟨u,s,f,g,d⟩ := rotate v k i m t L R fl fr h
  refine ⟨u,s,f,g,?_⟩
  rw [window_cost v _ _ L.clean R.clean,Fan.win,←e,Fan.bill]
  linarith

end
end ST.Branch
