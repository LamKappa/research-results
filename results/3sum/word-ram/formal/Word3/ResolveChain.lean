import Word3.ResolveFold

/-! Chain two scans in sequence, storing the first scalar result in a
    real register while the second scan works. The lengths add. -/
set_option autoImplicit false
namespace Word3.Resolve
open Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {L M : X → ℕ} {f g : X → ℤ} {a : ℕ}

theorem linear_pull (h : Linear C L f) (e : Embeds E C π) :
    Linear E (fun y => L (π y)) (fun y => f (π y)) := by
  refine ⟨e.bound h.word,?_⟩
  intro j hj
  obtain ⟨p⟩ := h.program j (e.first.trans hj)
  refine ⟨p.code,p.finish,p.large,p.clock,p.word,?_⟩
  intro y D m r
  have hc := r.cells
  have hb := r.bound
  rw [e.fence] at hc
  rw [e.n] at hb ⊢
  exact p.run ⟨e.ready r.data,r.room.trans (e.fence y).le,hc,r.short,hb,r.valid⟩

theorem widen (h : Linear C L f) (he : ∀ x, L x ≤ M x) : Linear C M f := by
  refine ⟨h.word,?_⟩
  intro a ha
  obtain ⟨p⟩ := h.program a ha
  refine ⟨p.code,p.finish,p.large,p.clock,p.word,?_⟩
  intro x D m r
  obtain ⟨y,t,hr,ht,hf,hv⟩ := p.run r
  exact ⟨y,t,hr,ht.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (he x))),hf,hv⟩

def pinned (C : Context X) (f : X → ℤ) (a : ℕ) (ha : C.first ≤ a) : Context X where
  n := C.n
  first := a+1
  fence := C.fence
  ready x D m := C.ready x D m ∧ m a = f x
  stable := fun h k => ⟨C.stable h.1 (k.expand (by omega) le_rfl),
    (k _ (.inl (Nat.lt_succ_self a))).trans h.2⟩

theorem chain (h : Linear C L f)
    (k : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
      Fast E (fun y => f (π y)) → Linear E (fun y => M (π y)) (fun y => g (π y))) :
    Linear C (fun x => L x+M x) g := by
  have part (a : ℕ) (ha : C.first ≤ a) : Linear (pinned C f a ha) M g :=
    k (E:=pinned C f a ha) (π:=id)
      ⟨fun _ => rfl,ha.trans (Nat.le_succ _),fun _ => rfl,fun h => h.1⟩
      (Fast.reg _ a (Nat.lt_succ_self _) (fun h => h.2) h.word)
  refine ⟨(part C.first le_rfl).word,?_⟩
  intro a ha
  obtain ⟨p⟩ := (widen h (M:=fun x => L x+M x) (fun _ => Nat.le_add_right ..)).program a ha
  obtain ⟨q⟩ := (widen (part a ha) (M:=fun x => L x+M x)
    (fun _ => Nat.le_add_left ..)).program (a+1) le_rfl
  let top := p.finish + q.finish
  have hp : p.finish ≤ top := Nat.le_add_right ..
  have hq : q.finish ≤ top := Nat.le_add_left ..
  have hl := q.large
  refine ⟨.seq p.code (.seq q.code (.atom (.copy a (a+1)))),top,by omega,
    p.clock+q.clock+1+18+1,p.word+q.word,?_⟩
  intro x D m r
  obtain ⟨u,t,h₁,ht,hp',hu⟩ := p.run (r.weaken hp (by omega))
  have hx := r.after h₁ hp' ha hp
  have hy : Init (pinned C f a ha) x D u q.finish q.word :=
    ⟨⟨hx.data,hu⟩,hq.trans hx.room,hx.cells,hx.short,hx.width (by omega),hx.valid⟩
  obtain ⟨v,b,h₂,hb,hq',hv⟩ := q.run hy
  have h₃ : Run D.input D.length D.words D.limit (.atom (.copy a (a+1))) v
      (Ram.set v a (v (a+1))) 16 :=
    .atom ⟨r.addr (by omega),r.addr (by omega)⟩ (h₂.safe hx.valid _)
  refine ⟨_,_,Run.seq h₁ (Run.seq h₂ h₃),?_,?_,(set_same ..).trans hv⟩
  · rw [show t+(b+16+1)+1=t+b+18 by omega]
    exact charge.extra (charge.plus ht hb) 18
  exact ((hp'.expand le_rfl hp).trans (hq'.expand (Nat.le_succ _) hq)).trans
    (Keep.store _ _ le_rfl (by omega))

theorem select {P : X → Prop} [DecidablePred P]
    (test : NatLinear C L (fun x => boolNat (P x))) (yes : Linear C L f) (no : Linear C L g) :
    Linear C L (fun x => if P x then f x else g x) := by
  have one := (Fast.const C 1).linear L
  apply (no.add ((yes.sub no).mul test)).change
  intro x
  by_cases e : P x <;> simp [boolNat,e]

end Word3.Resolve
