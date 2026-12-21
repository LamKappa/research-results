import Word3.Stamp

/-! Conditional updates, with all branches bounded inside the same
arena. The guard computation is always paid. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C E H : Context X} {x : X} {D : Device} {m u v : Store}
    {a b k w n : ℕ} {L N F : X → ℕ}

theorem Does.conditional {P : X → Prop} [DecidablePred P] {F : X → Store → Store}
    (test : Tests C P) (job : Does C (fun _ => 0) (Quiet C F))
    (stable : ∀ x m u, Keep m u C.first (C.fence x) →
      Keep (F x m) (F x u) C.first (C.fence x)) :
    Does C (fun _ => 0) (Quiet C fun x m => if P x then F x m else m) := by
  obtain ⟨p⟩ := Fast.program test C.first le_rfl
  obtain ⟨c,s,w,r,h⟩ := job
  refine ⟨.seq p.code (.test C.first .skip c),p.finish+s,p.word+w,
    p.clock+r+1+4+1,?_⟩
  intro x D m hz
  have hi := p.large.trans_le (Nat.le_add_right p.finish s)
  obtain ⟨u,t,hr,ht,k,v⟩ := p.run (hz.weaken (Nat.le_add_right ..) (Nat.le_add_right ..))
  have hu := hz.after hr k le_rfl (Nat.le_add_right ..)
  have he := k.expand le_rfl (le_trans (Nat.le_add_right ..) hz.room)
  have cond : Achieves D (if u C.first = 0 then .skip else c) u (charge (C.n x) 0 r)
      (fun y => Keep (if P x then F x m else m) y C.first (C.fence x)) := by
    by_cases active : P x
    · rw [ite_eq_right (show u C.first ≠ 0 by simp [v,boolNat,active]),ite_eq_left active]
      exact (h (hu.weaken (Nat.le_add_left ..) (Nat.le_add_left ..))).imp
        fun _ h' => (stable x m u he).trans h'
    · rw [ite_eq_left (show u C.first = 0 by simp [v,boolNat,active]),ite_eq_right active]
      exact (Achieves.skip he).le ((Nat.one_le_pow _ _ (Nat.zero_lt_of_lt (bits_two _))).trans
        (charge.ge ..))
  obtain ⟨y,b,hb,hc,g⟩ := cond
  refine ⟨y,_,.seq hr (.test (hz.addr hi) hb),?_,g⟩
  rw [show t+(b+3)+1=t+b+4 by omega]
  exact charge.extra (charge.plus (ht.trans (charge.ge ..)) hc) 4

theorem Does.maybe {P : X → Prop} [DecidablePred P] {f : X → ℤ}
    (test : Tests C P) (idx : NatFast C F) (val : Fast C f)
    (ok : ∀ {x D m}, C.ready x D m → F x < D.words) :
    Does C (fun _ => 0) (Quiet C fun x m => if P x then set m (F x) (f x) else m) := by
  apply Does.conditional test (Does.write idx (val.linear _) ok)
  intro x m u h j e
  simp [set,h j e]

end Word3.Ram
