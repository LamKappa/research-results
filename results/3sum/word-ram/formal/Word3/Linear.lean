import Word3.QuickSum
import Word3.SeriesSum

/-! A scalar readout whose clock has a variable linear factor. The
word magnitude and the work multiplier remain independent bounds. -/
set_option autoImplicit false
namespace Word3.Ram

def charge (n amount k : ℕ) := (amount+1)*bits n^k

variable {n l k j t u r : ℕ}

theorem charge.ge (n l k : ℕ) : bits n^k ≤ charge n l k :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem charge.up (h : t ≤ charge n l k) (e : k ≤ j) : t ≤ charge n l j :=
  h.trans (Nat.mul_le_mul_left _ (raised (bits_two _) e))

theorem charge.plus (h : t ≤ charge n l k) (g : u ≤ charge n l j) :
    t+u ≤ charge n l (k+j+1) := by
  apply (Nat.add_le_add h g).trans
  unfold charge
  rw [←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (plus_bound (bits_two _) le_rfl le_rfl)

theorem charge.extra (h : t ≤ charge n l k) (r : ℕ) :
    t+r ≤ charge n l (k+r+1) :=
  charge.plus h ((fixed (bits_two n) r).trans (charge.ge n l r))

theorem charge.repeat (h : t ≤ bits n^k) : t*l ≤ charge n l k := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.le_succ _) h

variable {X : Type} {C : Context X} {L : X → ℕ} {f g : X → ℤ} {a : ℕ}

structure LinearPlan (C : Context X) (L : X → ℕ) (f : X → ℤ) (a : ℕ) where
  code : Code
  finish : ℕ
  large : a < finish
  clock : ℕ
  word : ℕ
  run : ∀ {x D m}, Init C x D m finish word →
    ∃ y t, Run D.input D.length D.words D.limit code m y t ∧
      t ≤ charge (C.n x) (L x) clock ∧ Keep m y a finish ∧ y a = f x

structure Linear (C : Context X) (L : X → ℕ) (f : X → ℤ) : Prop where
  word : Bound C.n (fun x => (f x).natAbs)
  program : ∀ a, C.first ≤ a → Nonempty (LinearPlan C L f a)

def NatLinear (C : Context X) (L u : X → ℕ) := Linear C L (fun x => (u x:ℤ))

theorem Linear.change (h : Linear C L f) (e : ∀ x, f x=g x) : Linear C L g :=
  (funext e : f=g) ▸ h

theorem NatLinear.change {u v : X → ℕ} (h : NatLinear C L u) (e : ∀ x, u x=v x) :
    NatLinear C L v := (funext e : u=v) ▸ h

theorem Fast.linear (h : Fast C f) (L : X → ℕ) : Linear C L f := by
  refine ⟨h.word,fun a ha => ?_⟩
  obtain ⟨p⟩ := h.program a ha
  refine ⟨p.code,p.finish,p.large,p.clock,p.word,?_⟩
  intro x D m h
  obtain ⟨y,t,hr,ht,hk,hv⟩ := p.run h
  exact ⟨y,t,hr,ht.trans (charge.ge ..),hk,hv⟩

theorem NatFast.linear {u : X → ℕ} (h : NatFast C u) (L : X → ℕ) : NatLinear C L u :=
  Fast.linear h L

end Word3.Ram
