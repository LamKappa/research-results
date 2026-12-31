import DD.Tile.Check
/-!
A linear syntax interpreted over the reals. Each row is compiled separately
to a pair of natural numbers. The scale used on a hypothesis is allowed to
vanish, the scale on the conclusion is checked to be strictly positive.
-/
namespace DD.Tile
open Packed

structure Form where
  vec : Packed
  den : ℕ

def lattice : ℕ := 10^33 * 3^8 * 7^2

namespace Form
def num (k : ℕ) (a : Form) : Packed := a.vec.scale (k/a.den)
def data (a : Form) := a.num lattice
def factor (a : Form) := lattice / a.den * a.den

def plus (a b : Form) : Form :=
  let k := a.den.lcm b.den
  ⟨(a.num k).join (b.num k),k⟩
def minus (a : Form) := Form.mk a.vec.flip a.den
def times (q : ℚ) (a : Form) : Form :=
  ⟨(a.vec.scale q.num.toNat).join ((a.vec.scale (-q.num).toNat).flip),q.den*a.den⟩

def Interp (x : ℕ → ℝ) (a : Form) (t : ℝ) :=
  0 < a.den ∧ a.vec.Holds x ((a.den:ℝ)*t)

variable {x : ℕ → ℝ} {a b : Form} {u v : ℝ}

theorem Interp.num (hu : a.Interp x u) {k : ℕ} (h : a.den ∣ k) :
    (a.num k).Holds x (k*u) := by
  have z := hu.2.scale (k/a.den)
  rw [← mul_assoc,←Nat.cast_mul,Nat.div_mul_cancel h] at z
  exact z

theorem Interp.plus (hu : a.Interp x u) (hv : b.Interp x v) :
    (a.plus b).Interp x (u+v) := by
  refine ⟨Nat.lcm_pos hu.1 hv.1,?_⟩
  rw [mul_add]
  exact (hu.num (Nat.dvd_lcm_left ..)).join (hv.num (Nat.dvd_lcm_right ..))

theorem Interp.minus (hu : a.Interp x u) : a.minus.Interp x (-u) := by
  exact ⟨hu.1,by rw [mul_neg];exact hu.2.flip⟩

theorem Interp.times (hu : a.Interp x u) (q : ℚ) :
    (a.times q).Interp x ((q:ℝ)*u) := by
  refine ⟨Nat.mul_pos q.den_pos hu.1,?_⟩
  have s := (hu.2.scale q.num.toNat).join (hu.2.scale (-q.num).toNat).flip
  rw [← sub_eq_add_neg,←sub_mul] at s
  have z : (q.num.toNat:ℝ)-(-q.num).toNat = q.num := by
    exact_mod_cast (show (q.num.toNat:ℤ)-(-q.num).toNat=q.num by omega)
  rw [z] at s
  change _root_.DD.Tile.Packed.Holds x _ (((q.den*a.den:ℕ):ℝ)*((q:ℝ)*u))
  have eq : (q.den:ℝ)*(q:ℝ) = q.num := by
    have er := q.num_div_den
    have e : (q.num:ℝ)/(q.den:ℝ) = q := by exact_mod_cast er
    exact (mul_comm _ _).trans ((div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℝ) ≠ 0)).mp e).symm
  rw [Nat.cast_mul, mul_mul_mul_comm,eq]
  exact s

theorem Interp.data (h : a.Interp x u) : a.data.Holds x (a.factor*u) := by
  simpa only [Form.data,Form.num,Form.factor,Nat.cast_mul,mul_assoc] using h.2.scale (lattice/a.den)
end Form

inductive Term
  | nil
  | atom (i : ℕ)
  | posadd (l r : Term)
  | minsign (t : Term)
  | times (a : ℚ) (t : Term)
deriving Inhabited
namespace Term
instance : Zero Term := ⟨.nil⟩
instance : Add Term := ⟨.posadd⟩
instance : Neg Term := ⟨.minsign⟩
instance : Sub Term := ⟨fun a b => a + (-b)⟩
instance : SMul ℚ Term := ⟨.times⟩
noncomputable def eval (x : ℕ → ℝ) : Term → ℝ
  | .nil => 0
  | .atom i => x (i%ncell)
  | .posadd a b => a.eval x + b.eval x
  | .minsign a => -a.eval x
  | .times c a => c * a.eval x

@[simp] theorem ev_zero (x : ℕ → ℝ) : eval x 0 = 0 := rfl
@[simp] theorem ev_atom (x : ℕ → ℝ) (i : ℕ) : eval x (atom i) = x (i%ncell) := rfl
@[simp] theorem ev_add (x : ℕ → ℝ) (a b : Term) :
    eval x (a+b) = a.eval x + b.eval x := rfl
@[simp] theorem ev_neg (x : ℕ → ℝ) (a : Term) : eval x (-a) = -a.eval x := rfl
@[simp] theorem ev_sub (x : ℕ → ℝ) (a b : Term) :
    eval x (a-b) = a.eval x - b.eval x := by rw [sub_eq_add_neg (a.eval x)];rfl
@[simp] theorem ev_scale (x : ℕ → ℝ) (q : ℚ) (a : Term) :
    eval x (q • a) = q * a.eval x := rfl

def form : Term → Form
  | .nil => ⟨Packed.zero,1⟩
  | .atom i => ⟨Packed.unit (i%ncell),1⟩
  | .posadd a b => a.form.plus b.form
  | .minsign a => a.form.minus
  | .times c a => a.form.times c

theorem safe (x : ℕ → ℝ) (a : Term) : a.form.Interp x (a.eval x) := by
  induction a with
  | nil =>
    refine ⟨Nat.one_pos,?_⟩
    simp only [form,eval,mul_zero]
    exact Holds.zero x
  | atom i =>
    refine ⟨Nat.one_pos,?_⟩
    simp only [form,eval,Nat.cast_one,one_mul]
    exact Holds.unit x (Nat.mod_lt _ (by decide))
  | posadd a b u v => exact u.plus v
  | minsign a u => exact u.minus
  | times c a u => exact u.times c

theorem grant (x : ℕ → ℝ) {t : Term} (h : 0 ≤ t.eval x) : Credit x t.form.data :=
  ⟨_,(safe x t).data,mul_nonneg (Nat.cast_nonneg _) h⟩
end Term
end DD.Tile
