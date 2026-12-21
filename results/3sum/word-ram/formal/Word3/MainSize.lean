import Word3.LastColumn
import Word3.EmitRun
import Word3.Wrap

/-! Separate fixed-size arenas measured on the rounded grid. Bounds
which still contain a uniform constant are absorbed once, by raising
the small-size cutoff. No threshold on the values or multiplicities
of a particular instance is used. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}

abbrev arena : ℕ := 26606000
abbrev tick : ℕ := 29369650

variable (x : Prepare.Data T w)

def unit := x.z^arena
def cost := x.z^tick
def ptr (a : ℕ) := Setup.ranks x + a*unit x
def volume := ptr x 10
def weight := ptr x 1
def launch := unit x + 2*x.n + 1
def origin (K : ℕ) := Setup.ranks x+(launch x+K)
def width := Columns.size x.inst p m k x.n
def colWords := Columns.layout (Columns.dim κ x.n) (Columns.capacity p) x.inst.c (width x)

theorem positive : 1 ≤ unit x := Nat.one_le_pow _ _ x.grid.pos
theorem linear : x.n ≤ unit x :=
  x.fitted.enough.trans (Nat.pow_le_pow_right x.grid.pos (by decide : Scale.reserve ≤ arena))
theorem time : unit x ≤ cost x :=
  Nat.pow_le_pow_right x.grid.pos (by decide : arena ≤ tick)
theorem word : unit x ≤ (x.n+2)^2 :=
  Scale.fits_square x.fitted (by decide : arena ≤ (Scale.reserve-1)*2)
theorem work_word : cost x ≤ (x.n+2)^2 :=
  Scale.fits_square x.fitted (by decide : tick ≤ (Scale.reserve-1)*2)
theorem square : width x ≤ x.z^26604802 := by
  unfold width Prepare.Data.z
  have h := Columns.size_power T.cfg x.large x.ok
  unfold Columns.z at h
  exact h

theorem stretch {j : ℕ} (hj : j ≤ arena) : x.z^j ≤ unit x :=
  Nat.pow_le_pow_right x.grid.pos hj

theorem smaller : x.z^26604804 ≤ unit x := stretch x (j:=26604804) (by decide)

theorem narrow : width x ≤ unit x :=
  (square x).trans (stretch x (j:=26604802) (by decide))

theorem short : x.inst.c ≤ width x := by
  change x.inst.c ≤ x.inst.c * p^_
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (NeZero.pos _))

theorem above (a : ℕ) : Setup.ranks x ≤ ptr x a := Nat.le_add_right ..
theorem monotone {a b : ℕ} (h : a ≤ b) : ptr x a ≤ ptr x b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem succ (a : ℕ) : ptr x (a+1) = ptr x a+unit x := by
  rw [ptr,ptr,Nat.succ_mul,Nat.add_assoc]

theorem carry_bound : 2^Scale.internal κ x.n ≤ x.z :=
  Scale.carries κ ((le_max_left _ _ : 2 ≤ Scale.cutoff κ m k).trans x.large) x.fitted

theorem threshold {i A d j : ℕ} (e : i+1 ≤ j)
    (nlarge : A ^ Scale.reserve ≤ x.n) (h : d ≤ A*x.z^i) :
    d ≤ x.z^j := by
  have ha : A ≤ x.z :=
    (Nat.pow_le_pow_iff_left (by decide : Scale.reserve ≠ 0)).mp
      (nlarge.trans x.fitted.enough)
  exact h.trans ((Nat.mul_le_mul_right _ ha).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right x.grid.pos e)))

theorem column_cutoff (T : Routes.Kit κ p m k) (w : ℕ) :
    ∃ u, ∀ x : Prepare.Data T w, u ≤ x.n → colWords x ≤ unit x := by
  obtain ⟨j,hj⟩ := Columns.areas κ m k (Columns.capacity p)
  refine ⟨(2*Scale.factor j)^Scale.reserve,?_⟩
  intro y h
  have hh := (hj y.n y.large _ _ (short y)).trans (Columns.size_charge T.cfg y.large y.ok j)
  apply threshold y (i:=26604803) (by decide : 26604803+1 ≤ arena) h
  unfold Prepare.Data.z
  unfold Columns.z at hh
  exact hh

theorem core_cutoff (T : Routes.Kit κ p m k) (w : ℕ) :
    ∃ u, ∀ x : Prepare.Data T w, u ≤ x.n → Setup.tail x ≤ unit x := by
  obtain ⟨j,h⟩ := Setup.end_price T w
  refine ⟨(2*Scale.factor j)^Scale.reserve,?_⟩
  intro y hy
  have k := y.fitted.charge (i:=Scale.reserve) (A:=1) (t:=y.n)
    (by rw [one_mul];exact y.fitted.enough) j
  exact threshold y (by decide : Scale.reserve+1+1 ≤ arena) hy ((h y).trans k)

end Word3.Main
