import Word3.LinearChoice

/-! Composition on the actual short-word machine. The logical context
and the budget never occur in the program. The same execution produces
the postcondition and pays the claimed cost. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C E H : Context X} {x : X} {D : Device} {m u v : Store}
    {a b k w n : ℕ} {L N F : X → ℕ}

abbrev Goal (X : Type) := X → Device → Store → Store → Prop

def Does (C : Context X) (L : X → ℕ) (post : Goal X) : Prop :=
  ∃ (c : Code) (stop w k : ℕ), ∀ {x D m}, Init C x D m stop w →
    Achieves D c m (charge (C.n x) (L x) k) (post x D m)

def Quiet (C : Context X) (f : X → Store → Store) : Goal X :=
  fun x _ m u => Keep (f x m) u C.first (C.fence x)

variable {P Q R : Goal X}

theorem Does.imp (h : Does C L P)
    (f : ∀ {x D m y}, C.ready x D m → P x D m y → Q x D m y) :
    Does C L Q := by
  obtain ⟨code,stop,w,k,run⟩ := h
  exact ⟨code,stop,w,k,fun r => (run r).imp (fun _ p => f r.data p)⟩

theorem Does.widen (h : Does C L P) (hle : ∀ x, L x ≤ N x) : Does C N P := by
  obtain ⟨code,stop,w,k,run⟩ := h
  exact ⟨code,stop,w,k,fun {x _ _} r =>
    (run r).le (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hle x)))⟩

theorem Does.extend {Y : Type} {A : Context Y} {π : Y → X}
    (h : Does C L P) (e : Embeds A C π) :
    Does A (fun y => L (π y)) (fun y => P (π y)) := by
  obtain ⟨c,s,w,k,run⟩ := h
  refine ⟨c,s,w,k,?_⟩
  intro y dev m r
  have hc := r.cells
  have hb := r.bound
  rw [e.fence] at hc
  rw [e.n] at hb ⊢
  exact run ⟨e.ready r.data,r.room.trans (e.fence y).le,hc,r.short,hb,r.valid⟩

theorem Does.seq (h : Does C L P) (g : Does E N Q)
    (sn : ∀ x, E.n x = C.n x) (sf : ∀ x, E.fence x = C.fence x)
    (pass : ∀ {x D m y}, C.ready x D m → P x D m y → E.ready x D y)
    (combine : ∀ {x D m y z}, C.ready x D m → P x D m y → Q x D y z → R x D m z) :
    Does C (fun x => L x+N x) R := by
  obtain ⟨a,sa,wa,ka,ha⟩ := h.widen (N:=fun x => L x+N x) (fun _ => Nat.le_add_right ..)
  obtain ⟨b,sb,wb,kb,hb⟩ := g.widen (N:=fun x => L x+N x) (fun _ => Nat.le_add_left ..)
  refine ⟨.seq a b,sa+sb,wa+wb,ka+kb+1+1+1,?_⟩
  intro x D m r
  obtain ⟨y,t,h₁,h₂,h₃⟩ := ha (r.weaken (by omega) (by omega))
  have next : Init E x D y sb wb := by
    refine ⟨pass r.data h₃,?_,?_,r.short,?_,h₁.safe r.valid⟩
    · rw [sf];exact (Nat.le_add_left ..).trans r.room
    · rw [sf];exact r.cells
    · rw [sn];exact r.width (by omega)
  obtain ⟨z,u,g₁,g₂,g₃⟩ := hb next
  rw [sn] at g₂
  exact ⟨z,_,.seq h₁ g₁,charge.extra (charge.plus h₂ g₂) 1,combine r.data h₃ g₃⟩

theorem Does.write {i : X → ℕ} {f : X → ℤ} (hi : NatFast C i) (hf : Linear C L f)
    (ok : ∀ {x D m}, C.ready x D m → i x < D.words) :
    Does C L (Quiet C fun x m => set m (i x) (f x)) := by
  let a := C.first
  obtain ⟨p⟩ := Fast.program hi a le_rfl
  obtain ⟨q⟩ := hf.program (a+1) (by unfold a;omega)
  let top := max p.finish q.finish
  have l : p.finish ≤ top := le_max_left _ _
  have r : q.finish ≤ top := le_max_right _ _
  refine ⟨.seq p.code (.seq q.code (.atom (.store a (a+1)))),top,
    p.word+q.word,p.clock+q.clock+1+18+1,?_⟩
  intro x D m z
  obtain ⟨y,t,r₁,t₁,k₁,v₁⟩ := p.run (z.weaken l (by omega))
  obtain ⟨u,b,r₂,t₂,k₂,v₂⟩ := q.run ((z.after r₁ k₁ le_rfl l).weaken r (by omega))
  have ptr := (k₂ _ (.inl (Nat.lt_succ_self a))).trans v₁
  have addr : (Instr.store a (a+1)).access D.words D.length u :=
    ⟨z.addr (p.large.trans_le l),z.addr (q.large.trans_le r),by omega,by
      rw [ptr,Int.toNat_natCast];exact ok z.data⟩
  have safe := r₂.safe (r₁.safe z.valid) (a+1)
  refine ⟨_,_,.seq r₁ (.seq r₂ (.atom addr safe)),?_,?_⟩
  · rw [show t+(b+16+1)+1=t+b+18 by omega]
    exact charge.extra (charge.plus (t₁.trans (charge.ge ..)) t₂) 18
  · have frame := (k₁.expand le_rfl (l.trans z.room)).trans
      (k₂.expand (Nat.le_succ a) (r.trans z.room))
    intro j hj
    simp only [Instr.step,Instr.dest,Instr.value,ptr,Int.toNat_natCast,v₂,set,frame j hj]

end Word3.Ram
