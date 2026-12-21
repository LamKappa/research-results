import Word3.Linear

set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C : Context X} {L : X → ℕ} {f g h : X → ℤ} {a : ℕ}
theorem Linear.bin (hf : Linear C L f) (hg : Linear C L g) (op : Op)
    (eq : ∀ x, op.eval (f x) (g x) = h x)
    (hw : Bound C.n (fun x => (h x).natAbs)) : Linear C L h := by
  refine ⟨hw,?_⟩
  obtain ⟨w,hw⟩ := hw
  intro a ha
  obtain ⟨p⟩ := hf.program a ha
  obtain ⟨q⟩ := hg.program (a+1) (by omega)
  let z := max p.finish q.finish
  have l : p.finish ≤ z := le_max_left _ _
  have r : q.finish ≤ z := le_max_right _ _
  have u := p.large
  have v := q.large
  refine ⟨.seq p.code (.seq q.code (.atom (.bin a op a (a+1)))),z,by omega,
    p.clock+q.clock+1+18+1,p.word+q.word+w,?_⟩
  intro x D m h₀
  obtain ⟨n,t,hp,ht,hk,he⟩ := p.run (h₀.weaken l (by omega))
  have i := h₀.after hp hk ha l
  obtain ⟨y,b,hq,hb,hy,ey⟩ := q.run (i.weaken r (by omega))
  have fval := (hy _ (Or.inl (Nat.lt_succ_self a))).trans he
  have step : (Instr.bin a op a (a+1)).step D.input y = set y a (h x) := by
    unfold Instr.step
    rw [Instr.dest,Instr.value,ey,fval,eq]
  have hv : (Instr.bin a op a (a+1)).value D.input y = h x := by
    rw [Instr.value,ey,fval,eq]
  have addr : (Instr.bin a op a (a+1)).access D.words D.length y :=
    ⟨h₀.addr (by omega),h₀.addr (by omega),h₀.addr (by omega)⟩
  have hv' := (hw x).trans (h₀.width (by omega))
  refine ⟨_,_,.seq hp (.seq hq (.atom addr (hv ▸ hv'))),?_,?_,?_⟩
  · rw [show t+(b+16+1)+1=t+b+18 by omega]
    exact charge.extra (charge.plus ht hb) 18
  · rw [step]
    exact ((hk.expand le_rfl l).trans (hy.expand (by omega) r)).trans
      (Keep.store _ _ le_rfl (by omega))
  · rw [step,set_same]

theorem Linear.add (hf : Linear C L f) (hg : Linear C L g) : Linear C L (fun x => f x + g x) :=
  hf.bin hg .add (fun _ => rfl) ((hf.word.add hg.word).of_le fun _ => Int.natAbs_add_le ..)

theorem Linear.sub (hf : Linear C L f) (hg : Linear C L g) : Linear C L (fun x => f x - g x) :=
  hf.bin hg .sub (fun _ => rfl) ((hf.word.add hg.word).of_le fun x => by
    rw [sub_eq_add_neg]
    simpa using Int.natAbs_add_le (f x) (-g x))

theorem Linear.mul (hf : Linear C L f) (hg : Linear C L g) : Linear C L (fun x => f x * g x) :=
  hf.bin hg .mul (fun _ => rfl) ((hf.word.mul hg.word).of_le fun x => (Int.natAbs_mul (f x) (g x)).le)

theorem Linear.lt (hf : Linear C L f) (hg : Linear C L g) :
    NatLinear C L (fun x => boolNat (f x < g x)) := by
  apply hf.bin hg .lt
  · intro x;simp [Op.eval,boolNat,apply_ite (Nat.cast : ℕ → ℤ)]
  · apply (Bound.const _ 1).of_le; intro x; simp [boolNat];split <;> decide

variable {u v : X → ℕ}

theorem NatLinear.add (h : NatLinear C L u) (k : NatLinear C L v) :
    NatLinear C L (fun x => u x + v x) :=
  (Linear.add h k).change fun _ => by simp

theorem NatLinear.mul (h : NatLinear C L u) (k : NatLinear C L v) :
    NatLinear C L (fun x => u x * v x) :=
  (Linear.mul h k).change fun _ => by simp

theorem NatLinear.lt (h : NatLinear C L u) (k : NatLinear C L v) :
    NatLinear C L (fun x => boolNat (u x < v x)) :=
  (Linear.lt h k).change fun _ => by simp

end Word3.Ram
