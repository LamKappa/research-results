import Word3.TourLoop
set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C E H : Context X} {x : X} {D : Device} {m u v : Store}
    {a b k w n : ℕ} {L N F : X → ℕ}
namespace Tour

variable (T : Tour C N) {cost : X → ℕ → ℕ}

theorem run (len : NatFast C N) (step : Does T.stage (paid N cost) T.next) :
    Does C (fun x => volume (cost x) (N x)) (fun x D m => T.state x D m 0) := by
  obtain ⟨p⟩ := Fast.program len C.first le_rfl
  obtain ⟨q,b,h,k,go⟩ := step
  let top := p.finish + b + (C.first+2)
  have hs : C.first+2 ≤ top := Nat.le_add_left ..
  have hh : p.finish ≤ top := by unfold top;omega
  have hq : b ≤ top := by unfold top;omega
  refine ⟨program C.first p.code q,top,p.word+h,p.clock+(k+21+1+3+1)+1+18+1,?_⟩
  intro x D m r
  obtain ⟨u,t,r₁,t₁,k₁,v₁⟩ := p.run (r.weaken hh (by omega))
  have ht : C.first+1 < D.words := r.addr (by omega)
  have h₁ : Run D.input D.length D.words D.limit (.atom (.const (C.first+1) 1)) u
      (set u (C.first+1) 1) 16 := .atom ht (show (1:ℤ).natAbs ≤ D.limit by
        have := r.short;omega)
  have keep : Keep m (set u (C.first+1) 1) C.first (C.fence x) :=
    (k₁.expand le_rfl (hh.trans r.room)).trans
      (Keep.store _ _ (by omega) (by have := r.room;omega))
  have start : T.Live x D m (N x) (set u (C.first+1) 1) :=
    ⟨T.start r.data keep,le_rfl,(set_ne _ _ (by omega)).trans v₁,set_same ..,
      h₁.safe (r₁.safe r.valid)⟩
  obtain ⟨z,u',hr,hc,hz⟩ := loop r hs hq (by omega : h ≤ p.word+h) go start
  refine ⟨z,_,.seq r₁ (.seq h₁ hr),?_,hz⟩
  rw [show t+(16+u'+1)+1=t+u'+18 by omega]
  exact charge.extra (charge.plus (t₁.trans (charge.ge ..)) (hc.trans (clock_bound ..))) 18

theorem fixed (len : NatFast C N) (step : Does T.stage (fun j => L j.1.1) T.next) :
    Does C (fun x => N x*(L x+1)) (fun x D m => T.state x D m 0) := by
  have h := run (cost:=fun x _ => L x) T len step
  apply h.widen
  intro x
  simp [volume]

end Tour
end Word3.Ram
