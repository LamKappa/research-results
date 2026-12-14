import ST.Ticket
namespace ST.Branch
open Local Law

variable {V : Type} {d k : ℕ} {z : Decision}

/-- For any fixed orientation and any consistent incoming history, one
simultaneous choice on the original tree attains the conditional ticket. -/
theorem joint (t : Branch V) (p : t.Pos) (h : t.raw) (z : Decision)
    (c : Correct d k z) : ∃ u, Earns t u d k z := by
  induction t generalizing d k z with
  | leaf v =>
    exact ⟨.leaf v,.leaf v,trivial,by simp [label],fun _ => ⟨trivial,rfl⟩,
      fun _ => ⟨trivial,fun _ => rfl⟩,by simp [score,ticket]⟩
  | node v mark l a r b il ir =>
    obtain ⟨rfl,l0,r0⟩ := h
    obtain ⟨x,hx,lx⟩ := obtain_ge (Phase.after rates z.phase true) (l.ticket (d+1))
    obtain ⟨y,hy,ly⟩ := obtain_ge (Phase.after rates z.phase false) (r.ticket (d+1))
    obtain ⟨L,f⟩ := il p.1 l0 x (c.left hx)
    obtain ⟨R,g⟩ := ir p.2.2.1 r0 y (c.right hy)
    let t0 := node v .ordinary l a r b
    let u0 := node v .ordinary L a R b
    have eq : Similar t0 u0 := .node f.same g.same
    have uP := eq.pos p
    have step : u0.score k - prize (fan l a r b) d z.chosen ≤ t0.score k - t0.ticket d z := by
      unfold u0 t0
      rw [ordinary_score,ordinary_score,ticket]
      linarith [f.earns,g.earns]
    by_cases q : 3≤d ∧ z.chosen≠0
    · have off := c.block q.2
      obtain ⟨rl,wl⟩ := f.two (after_no2 (off ▸ hx))
      obtain ⟨rr,wr⟩ := g.two (after_no2 (off ▸ hy))
      obtain ⟨u,j,leg,top,saving⟩ := improve v k rl rr f.legal g.legal uP
      refine ⟨u,eq.trans j,leg,fun i j h => ⟨q.1,top i j h⟩,?_,?_,?_⟩
      · exact fun loose => (q.2 loose.1).elim
      · intro e
        exact (q.2 (by rw [e];rfl)).elim
      have same : fan L a R b = fan l a r b := by rw [fan,wl,wr,fan]
      rw [same] at saving
      rw [prize,ite_eq_left q,c.exact q.1 q.2] at step
      exact saving.trans step
    rw [prize,ite_eq_right q,sub_zero] at step
    refine ⟨u0,eq,⟨f.legal,g.legal,f.safe c,trivial⟩,by simp [u0,label],?_,?_,step⟩
    · intro loose
      obtain ⟨cl,e⟩ := f.kept (loose.left hx)
      exact ⟨⟨rfl,cl⟩,by simp [u0,spine,e]⟩
    intro e
    rw [e] at hx hy
    have lx : Loose x := by rw [after_no1 hx];exact ⟨rfl,.inl rfl⟩
    have ly : Loose y := by rw [after_no1 hy];exact ⟨rfl,.inl rfl⟩
    obtain ⟨fl,le⟩ := f.kept lx
    obtain ⟨gr,re⟩ := g.kept ly
    exact ⟨⟨rfl,fl,gr⟩,fun _ => by simp [u0,wing,le,re]⟩

end ST.Branch
