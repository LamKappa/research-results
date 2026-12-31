import BOne.ColArea
import BOne.GridCost
import BOne.EmitterContract

/-! Adapted from Word3/MainSize.lean. Ten arenas use the new common
grid. The input and terminal cutoffs are independent of list contents. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 760000
namespace BOne.Main
open Word3 Word3.Ram Word3.Carry Word3.Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
  {D : Device} {s y z : Store}

abbrev arena := Physical.Task.span
abbrev tick := Physical.Task.steps+2

variable (x : Setup.Data T w)
def unit := x.z^arena
def cost := x.z^tick
def ptr (a : ℕ) := Setup.ranks x + a*unit x
def volume := ptr x 10
def weight := ptr x 1
def launch := unit x + 2*x.n + 1
def origin (K : ℕ) := Setup.ranks x+(launch x+K)
def width := Bins.size x.inst p m k x.n
def colWords := Columns.layout (Bins.dim κ x.n) (Bins.capacity p) x.inst.c (width x)

theorem positive : 1 ≤ unit x := Nat.one_le_pow _ _ x.positive
theorem linear : x.n ≤ unit x :=
  x.fitted.enough.trans (Nat.pow_le_pow_right x.positive (by decide : Dims.reserve ≤ arena))
theorem time : unit x ≤ cost x :=
  Nat.pow_le_pow_right x.positive (by decide : arena ≤ tick)
theorem word : unit x ≤ (x.n+2)^2 :=
  x.fitted.fits_square (by decide : arena ≤ (Dims.reserve-2)*2)
theorem work_word : cost x ≤ (x.n+2)^2 :=
  x.fitted.fits_square (by decide : tick ≤ (Dims.reserve-2)*2)

theorem square : width x ≤ x.z^Seven.memBits := by
  have h := x.fitted.axis_bounds (a:=Seven.highBits) (by decide) (by decide)
  have he := Nat.mul_le_mul (x.ok.lengthC.trans x.fitted.lower_grid) h.2
  rw [←pow_add] at he
  exact he

theorem stretch {j : ℕ} (hj : j ≤ arena) : x.z^j ≤ unit x :=
  Nat.pow_le_pow_right x.positive hj

theorem smaller : x.z^Physical.Task.reserved ≤ unit x :=
  stretch x (j:=Physical.Task.reserved) (by decide)

theorem narrow : width x ≤ unit x := (square x).trans (stretch x (j:=Seven.memBits) (by decide))

theorem short : x.inst.c ≤ width x := by
  change x.inst.c ≤ x.inst.c * p^_
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (NeZero.pos _))

theorem above (a : ℕ) : Setup.ranks x ≤ ptr x a := Nat.le_add_right ..
theorem monotone {a b : ℕ} (h : a ≤ b) : ptr x a ≤ ptr x b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem succ (a : ℕ) : ptr x (a+1) = ptr x a+unit x := by
  rw [ptr,ptr,Nat.succ_mul,Nat.add_assoc]

theorem carry_bound : 2^Dims.internal κ x.n ≤ x.z := x.carries

theorem threshold {i A d j : ℕ} (e : i+1 ≤ j)
    (nlarge : A ^ Dims.reserve ≤ x.n) (h : d ≤ A*x.z^i) :
    d ≤ x.z^j := by
  have ha : A ≤ x.z :=
    (Nat.pow_le_pow_iff_left (by decide : Dims.reserve ≠ 0)).mp
      (nlarge.trans x.fitted.enough)
  exact h.trans ((Nat.mul_le_mul_right _ ha).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right x.positive e)))

theorem column_cutoff (T : Setup.Rig κ p m k) (w : ℕ) :
    ∃ u, ∀ x : Setup.Data T w, u ≤ x.n → colWords x ≤ unit x := by
  obtain ⟨j,hj⟩ := Bins.areas κ p m k (Bins.capacity p)
  refine ⟨(2*Dims.factor j)^Dims.reserve,?_⟩
  intro y h
  have q := y.fitted.charge (i:=Seven.memBits) (A:=1) (t:=width y)
    (by rw [one_mul];exact square y) j
  exact threshold y (by decide : Seven.memBits+1+1 ≤ arena) h
    ((hj y.n y.large _ _ (short y)).trans q)

theorem core_cutoff (T : Setup.Rig κ p m k) (w : ℕ) :
    ∃ u, ∀ x : Setup.Data T w, u ≤ x.n → Setup.tail x ≤ unit x := by
  obtain ⟨j,h⟩ := Setup.end_price T w
  refine ⟨(2*Dims.factor j)^Dims.reserve,?_⟩
  intro y hy
  have v := y.fitted.charge (i:=Dims.reserve) (A:=1) (t:=y.n)
    (by rw [one_mul];exact y.fitted.enough) j
  exact threshold y (by decide : Dims.reserve+1+1 ≤ arena) hy ((h y).trans v)

end BOne.Main
