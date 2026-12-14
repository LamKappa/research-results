import RealT4.Iterate

/-! Nest a bounded family of forms in a new outer digit. The child programs
receive the digit as a computed short word. The two input records and the request
are still handled separately. -/
noncomputable section
namespace RealT4.Circuit
open RealT4.Machine
variable {I X A B Q Y : Type} [Fmt X] [Fmt A] [Fmt B] [Fmt Q] [Fmt Y]
  {C : Context I X}

def Width.turn (w : Width C) := codeEach C w.n (Eval.free (C:=C) w.get)

def raised (w : Width C) (f : Field C A Y) : Field w.turn A Y where
  val p := f.val p.val.1
  cpu D r he env _ x :=
    f.cpu D (fun j => (r j).val.1) he env.left x

def onLevel (w : Width C) (f : Role C w.n A) : Field w.turn A Edge where
  val p x := f.atLevel p.val.1 p.val.2 x
  cpu D r he env _ x :=
    f.emit D (fun j => (r j).val.1) he env.left env.right (fun j => (r j).property) x

def Width.sub (w v : Width C) : Width w.turn :=
  v.per w.turn (fun p => p.val.1) (fun _ => rfl) w.turn.unit.use.left

def outer (w : Width C) (m : I → ℕ) (d : Eval C.unit m)
    {N : Turns w.n → ℕ} (eq : ∀ p, N p=m p.val.1)
    (f : Role w.turn N A) : Role C (fun i => w.n i * m i) A where
  atLevel i s x := if h : s/m i < w.n i then
    f.atLevel ⟨(i,s/m i),h⟩ (s%m i) x else eConst 0
  emit := by
    intro J E inst D r he env t idx ht x row
    let b := Eval.unitUse (C:=C) d D r he env
    have hp : ∀ j, 0<m (r j) := by
      intro j
      have := ht j
      by_contra h
      rw [show m (r j)=0 by omega,mul_zero] at this
      omega
    have hs := fun j => (Nat.div_lt_iff_lt_mul (hp j)).mpr (ht j)
    let p := fun j => (⟨(r j,t j/m (r j)),hs j⟩:Turns w.n)
    have inner : ∀ j, t j%m (r j)<N (p j) :=
      fun j => (Nat.mod_lt _ (hp j)).trans_eq (eq (p j)).symm
    let go := f.emit D p he (env.both (idx.div b)) (idx.mod b) inner row
    exact go.change (fun j => by rw [dite_eq_left (hs j)])

def Form.stack (w : Width C) (m : I → ℕ) (d : Eval C.unit m) (bd : Tiny C m)
    (f : Form w.turn A B Q) (eq : ∀ p, f.n p = m p.val.1) : Form C A B Q where
  n := fun i => w.n i*m i
  depth := w.get.mul d
  small := w.small.times bd
  a := outer w m d eq f.a
  b := outer w m d eq f.b
  q := outer w m d eq f.q

theorem Form.stack_val (w : Width C) (m : I → ℕ) (d : Eval C.unit m) (bd : Tiny C m)
    (f : Form w.turn A B Q) (eq : ∀ p, f.n p = m p.val.1)
    (i : I) (x : A) (y : B) (z : Q) (F : ℕ → ℤ)
    (he : ∀ j, ∀ hj : j<w.n i, f.value ⟨(i,j),hj⟩ x y z = F j) :
    (Form.stack w m d bd f eq).value i x y z = ∑ j ∈ Finset.range (w.n i), F j := by
  let block := fun (j k : ℕ) =>
    if h : j < w.n i then
      let p : Turns w.n := ⟨(i,j),h⟩
      hit (f.a.atLevel p k x) (f.b.atLevel p k y) (f.q.atLevel p k z)
    else 0
  unfold value
  apply Eq.trans _ ((sum_grid (w.n i) (m i) block).trans ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    have ht : j < w.n i*m i := Finset.mem_range.mp hj
    have hp : 0<m i := by by_contra h;rw [show m i=0 by omega,mul_zero] at ht;omega
    have hk := (Nat.div_lt_iff_lt_mul hp).mpr ht
    simp only [Form.stack,outer,block,dite_eq_left hk]
  · apply Finset.sum_congr rfl
    intro j hj
    have hk := Finset.mem_range.mp hj
    rw [← he j hk,value,eq]
    simp only [block,dite_eq_left hk]

end RealT4.Circuit
