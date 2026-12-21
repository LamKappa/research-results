import Word3.Linear

set_option autoImplicit false
namespace Word3.Ram
open Counter
variable {X : Type} {C : Context X} {N : X → ℕ} {V : X → ℕ → ℤ}

theorem Linear.fold (hN : NatFast C N) (hV : Held C.n N V)
    (start : Fast C (fun x => V x (N x)))
    (step : ∀ a (ha : C.first ≤ a), Fast (env C N V a ha) (fun y => V y.1 y.2.val)) :
    Linear C N (fun x => V x 0) := by
  obtain ⟨u,hu⟩ := hV
  refine ⟨⟨u,fun x => hu x 0 (Nat.zero_le _)⟩,?_⟩
  intro a ha
  obtain ⟨p⟩ := start.program a ha
  obtain ⟨q⟩ := Fast.program hN (a+1) (by omega)
  obtain ⟨r⟩ := (step a ha).program (a+3) le_rfl
  let top := max p.finish (max q.finish r.finish)
  have hp : p.finish ≤ top := le_max_left _ _
  have hq : q.finish ≤ top := (le_max_left _ _).trans (le_max_right _ _)
  have hr : r.finish ≤ top := (le_max_right _ _).trans (le_max_right _ _)
  have space := r.large.trans_le hr
  refine ⟨Counter.program a p.code q.code r.code,top,p.large.trans_le hp,
    (p.clock+q.clock+1)+(r.clock+38+1)+1+22+1,p.word+q.word+r.word,?_⟩
  intro x D m init
  obtain ⟨y,t,ry,ty,ky,ey⟩ := p.run (init.weaken hp (by omega))
  have first := init.after ry ky ha hp
  obtain ⟨z,b,rz,tz,kz,ez⟩ := q.run (first.weaken hq (by omega))
  have second := first.after rz kz (by omega) hq
  have fix1 : Run D.input D.length D.words D.limit (.atom (.const (a+2) 1))
      z (set z (a+2) 1) 16 :=
    .atom (second.addr (by omega)) (show (1:ℤ).natAbs ≤ D.limit by
      have := second.addr space;have := second.short;omega)
  have keep := Keep.store z (1:ℤ) (by omega : a ≤ a+2) (by omega : a+2 < top)
  have h₀ : Inv C x D a top (p.word+q.word+r.word) N V m (N x) (set z (a+2) 1) :=
    ⟨second.after fix1 keep ha le_rfl,le_rfl,
      ((ky.expand le_rfl hp).trans (kz.expand (by omega) hq)).trans keep,
      (set_ne _ _ (by omega)).trans ((kz _ (.inl (by omega))).trans ey),
      (set_ne _ _ (by omega)).trans ez,set_same ..⟩
  obtain ⟨out,t',h',ht,hkeep,hvalue⟩ := Counter.loop ha r hr (by omega) h₀
  refine ⟨out,_,.seq ry (.seq rz (.seq fix1 h')),?_,hkeep,hvalue⟩
  let l := bits (C.n x)
  have hl : 2 ≤ l := bits_two _
  have c₁ := (plus_bound hl ty tz).trans (charge.ge _ (N x) _)
  have c₂ := charge.repeat (l:=N x) (plus_bound hl (le_refl (l^r.clock)) (fixed hl 38))
  have c₃ := charge.extra (charge.plus c₁ c₂) 22
  apply le_trans _ c₃
  change t' ≤ 3+(l^r.clock+34+4)*N x at ht
  rw [show l^r.clock+34+4=l^r.clock+38 by omega] at ht
  omega

theorem NatLinear.sum
    {f : (x : X) → Fin (N x) → ℕ} (len : NatFast C N) (h : ReadEach C N f) :
    NatLinear C N (fun x => ∑ j, f x j) := by
  let V := fun x i => (rest f x i:ℤ)
  have hb := rest_max h len
  have z : NatLinear C N (fun x => rest f x 0) := by
    apply Linear.fold (V:=V) len hb
    · change NatFast C (fun x => rest f x (N x))
      apply (NatFast.const C 0).change
      intro x
      symm
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.not_le.mpr j.isLt)
    · intro a ha
      have ac : NatFast (env C N V a ha) (fun y => rest f y.1 (y.2.val+1)) :=
        acc hb a ha
      have b := h (down C N V a ha) Sigma.snd (index len.word V a ha)
      exact NatFast.change (ac.add b) (g:=fun y => rest f y.1 y.2.val) (fun y => (rest_step f y.1 y.2).symm)
  simpa [rest] using z

end Word3.Ram
