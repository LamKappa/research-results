import Word3.Quick

set_option autoImplicit false
namespace Word3.Ram

variable {X : Type} {C : Context X} {f g h : X → ℤ}

theorem Fast.bin (hf : Fast C f) (hg : Fast C g) (op : Op)
    (eq : ∀ x, op.eval (f x) (g x) = h x)
    (hw : Bound C.n (fun x => (h x).natAbs)) : Fast C h := by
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
    have ht' := plus_bound (bits_two _) (plus_bound (bits_two _) ht hb) (fixed (bits_two (C.n x)) 18)
    exact ht'
  · rw [step]
    exact ((hk.expand le_rfl l).trans (hy.expand (by omega) r)).trans
      (Keep.store _ _ le_rfl (by omega))
  · rw [step,set_same]

theorem Fast.add (hf : Fast C f) (hg : Fast C g) : Fast C (fun x => f x + g x) :=
  hf.bin hg .add (fun _ => rfl) ((hf.word.add hg.word).of_le fun _ => Int.natAbs_add_le ..)

theorem Fast.sub (hf : Fast C f) (hg : Fast C g) : Fast C (fun x => f x - g x) :=
  hf.bin hg .sub (fun _ => rfl) ((hf.word.add hg.word).of_le fun x => by
    rw [sub_eq_add_neg]
    simpa using Int.natAbs_add_le (f x) (-g x))

theorem Fast.mul (hf : Fast C f) (hg : Fast C g) : Fast C (fun x => f x * g x) :=
  hf.bin hg .mul (fun _ => rfl) ((hf.word.mul hg.word).of_le fun x => (Int.natAbs_mul (f x) (g x)).le)

theorem Fast.pow (hf : Fast C f) (k : ℕ) : Fast C (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using const C 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

def boolNat (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

theorem Fast.eq (hf : Fast C f) (hg : Fast C g) :
    NatFast C (fun x => boolNat (f x = g x)) := by
  apply hf.bin hg .eq
  · intro x;simp [Op.eval,boolNat,apply_ite (Nat.cast : ℕ → ℤ)]
  · apply (Bound.const _ 1).of_le; intro x; simp [boolNat];split <;> decide

theorem Fast.lt (hf : Fast C f) (hg : Fast C g) :
    NatFast C (fun x => boolNat (f x < g x)) := by
  apply hf.bin hg .lt
  · intro x;simp [Op.eval,boolNat,apply_ite (Nat.cast : ℕ → ℤ)]
  · apply (Bound.const _ 1).of_le; intro x; simp [boolNat];split <;> decide

variable {u v : X → ℕ}

theorem NatFast.add (h : NatFast C u) (k : NatFast C v) :
    NatFast C (fun x => u x + v x) :=
  (Fast.add h k).change fun _ => by simp

theorem NatFast.mul (h : NatFast C u) (k : NatFast C v) :
    NatFast C (fun x => u x * v x) :=
  (Fast.mul h k).change fun _ => by simp

theorem NatFast.pow (h : NatFast C u) (k : ℕ) :
    NatFast C (fun x => u x ^ k) :=
  (Fast.pow h k).change fun _ => by simp

theorem NatFast.sub_le (h : NatFast C u) (k : NatFast C v) (e : ∀ x, v x ≤ u x) :
    NatFast C (fun x => u x - v x) :=
  (Fast.sub h k).change fun x => (Nat.cast_sub (e x)).symm

theorem NatFast.eq (h : NatFast C u) (k : NatFast C v) :
    NatFast C (fun x => boolNat (u x = v x)) :=
  (Fast.eq h k).change fun _ => by simp

theorem NatFast.lt (h : NatFast C u) (k : NatFast C v) :
    NatFast C (fun x => boolNat (u x < v x)) :=
  (Fast.lt h k).change fun _ => by simp

theorem NatFast.div (h : NatFast C u) (k : NatFast C v) :
    NatFast C (fun x => u x / v x) := by
  apply Fast.bin h k .div
  · intro x;by_cases e : v x = 0 <;> simp [Op.eval,e,Int.natCast_ediv]
  · simpa only [Int.natAbs_natCast] using h.word.of_le (fun x => Nat.div_le_self (u x) (v x))

theorem NatFast.mod (h : NatFast C u) (k : NatFast C v) (d : ∀ x, 0 < v x) :
    NatFast C (fun x => u x % v x) := by
  apply Fast.bin h k .mod
  · intro x;simp [Op.eval,(d x).ne',Int.natCast_emod]
  · simpa only [Int.natAbs_natCast] using h.word.of_le (fun x => Nat.mod_le (u x) (v x))

end Word3.Ram
