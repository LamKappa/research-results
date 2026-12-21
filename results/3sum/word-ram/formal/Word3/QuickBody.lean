import Word3.QuickState

set_option autoImplicit false
namespace Word3.Ram.Counter
variable {X : Type} {C : Context X} {N : X → ℕ} {V : X → ℕ → ℤ}
    {a endAt w i : ℕ} {x : X} {D : Device} {m u : Store}

theorem step (ha : C.first ≤ a) (p : Next C N V a ha)
    (hs : p.finish ≤ endAt) (hw : p.word ≤ w)
    (h : Inv C x D a endAt w N V u (i+1) m) :
    m (a+1) ≠ 0 ∧ Achieves D (body a p.code) m (bits (C.n x)^p.clock+34)
      (Inv C x D a endAt w N V u i) := by
  refine ⟨by rw [h.todo];omega,?_⟩
  have hi := h.index
  have he := p.large.trans_le hs
  have dec := h.dec he
  let y := set m (a+1) i
  have hy : Keep m y a endAt := Keep.store _ _ (by omega) (by omega)
  have h₁ := h.room.after dec hy ha le_rfl
  have remain : y (a+2) = 1 := (set_ne _ _ (by omega)).trans h.one
  let pos : Range N := ⟨x,⟨i,hi⟩⟩
  have start : Init (env C N V a ha) pos D y p.finish p.word := by
    have z := h₁.weaken hs hw
    exact ⟨⟨z.data,(set_ne _ _ (by omega : a ≠ a+1)).trans h.result,set_same ..⟩,
      z.room,z.cells,z.short,z.bound,z.valid⟩
  obtain ⟨r,t,hr,ht,hk,hv⟩ := p.run start
  have h₂ := h₁.after hr hk (by omega) hs
  have ret : Run D.input D.length D.words D.limit (.atom (.copy a (a+3)))
      r (set r a (r (a+3))) 16 :=
    .atom ⟨h₂.addr (by omega),h₂.addr he⟩ (h₂.valid _)
  have ky : Keep r (set r a (r (a+3))) a endAt := Keep.store _ _ le_rfl (by omega)
  refine ⟨_,_,.seq dec (.seq hr ret),?_,h₂.after ret ky ha le_rfl,by omega,
    ((h.frame.trans hy).trans (hk.expand (by omega) hs)).trans ky,
    (set_same ..).trans hv,?_,?_⟩
  · change t ≤ bits (C.n x)^p.clock at ht
    omega
  · exact (set_ne _ _ (by omega)).trans ((hk _ (.inl (by omega))).trans (set_same ..))
  · exact (set_ne _ _ (by omega)).trans ((hk _ (.inl (by omega))).trans remain)

theorem loop (ha : C.first ≤ a) (p : Next C N V a ha)
    (hs : p.finish ≤ endAt) (hw : p.word ≤ w)
    (h : Inv C x D a endAt w N V u (N x) m) :
    Achieves D (.loop (a+1) (body a p.code)) m (3+(bits (C.n x)^p.clock+34+4)*N x)
      (fun r => Keep u r a endAt ∧ r a = V x 0) :=
  Achieves.repeat (h.room.addr (by have := p.large;omega))
    (fun _ v => ⟨v.todo,v.frame,v.result⟩) (fun _ _ => step ha p hs hw) h

end Word3.Ram.Counter
