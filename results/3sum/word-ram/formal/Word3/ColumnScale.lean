import Word3.ColumnBudget
import Word3.ColumnSeed
import Word3.Overhead

/-! Uniform independent constants for the number of machine words,
    elapsed time and word size on the large branch. All three estimates
    include the complete array of original (possibly repeated) targets. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
namespace Word3.Columns
open Word3.Ram Probe.Axes Word3.Zero.Low

variable {κ m a p n g K : ℕ}

abbrev Large (κ m a : ℕ) := {n : ℕ // Scale.cutoff κ m a ≤ n}
def dim (κ n : ℕ) := Scale.internal κ n + 1
def z (m a n : ℕ) := Scale.root m a (Scale.outer m a n)

theorem digit_small (κ m a : ℕ) :
    Tiny (fun n : Large κ m a => n.val) (fun n => dim κ n.val) := by
  apply ((Tiny.const _ (κ+2)).mul (bits_tiny _)).of_le
  intro x
  exact Scale.digit_width κ ((le_max_left _ _ : 2 ≤ Scale.cutoff κ m a).trans x.property)

theorem p_high (cfg : Scale.Settings κ p m a) (hn : Scale.cutoff κ m a ≤ n) :
    p^high p m a n ≤ (n+2)^2 :=
  (grid_of_settings cfg hn).dimensions.2.1.trans
    (Scale.fits_square (Scale.large_fit cfg hn) (by decide))

theorem high_small (cfg : Scale.Settings κ p m a) :
    Tiny (fun n : Large κ m a => n.val) (fun n => high p m a n.val) := by
  have he : Bound (fun n : Large κ m a => n.val) (fun n => p ^ high p m a n.val) :=
    ⟨2,fun n => p_high cfg n.property⟩
  refine he.bit_size.of_le fun x => ?_
  have hp : 2 ≤ p := (by decide : 2 ≤ 512).trans cfg.psize
  have hpu := Nat.pow_le_pow_left hp (high p m a x.val)
  have hpos : p ^ high p m a x.val ≠ 0 := (Nat.pow_pos (by omega : 0 < p)).ne'
  exact ((Nat.le_log2 hpos).mpr hpu).trans (Nat.le_succ _)

theorem size_power (cfg : Scale.Settings κ p m a) (hn : Scale.cutoff κ m a ≤ n)
    {x : Instance} (hx : Admissible x n κ g) :
    size x p m a n ≤ z m a n ^ 26604802 := by
  have h₁ := hx.lengthC.trans (Scale.large_fit cfg hn).enough
  have h₂ := (grid_of_settings cfg hn).dimensions.2.1
  have h := Nat.mul_le_mul h₁ h₂
  rw [←pow_add,show Scale.reserve + (Scale.H + 3) = 26604802 by decide] at h
  unfold z
  exact h

theorem size_charge (cfg : Scale.Settings κ p m a) (hn : Scale.cutoff κ m a ≤ n)
    {x : Instance} (hx : Admissible x n κ g) (j : ℕ) :
    charge n (size x p m a n) j ≤ (2*Scale.factor j)*z m a n^26604803 := by
  have h : size x p m a n ≤ 1*z m a n^26604802 := by
    rw [one_mul]; exact size_power cfg hn hx
  unfold z at h ⊢
  have hv := (Scale.large_fit cfg hn).charge (i:=26604802) (A:=1) h j
  rw [show 26604802+1=26604803 by decide] at hv
  exact hv

theorem clocks (cfg : Scale.Settings κ p m a) (K : ℕ) :
    ∃ j, ∀ n, Scale.cutoff κ m a ≤ n → ∀ U,
      budget κ (high p m a n) (dim κ n) K U (terminalTime n (Scale.base κ) (κ+2) K)
        ≤ charge n U j := by
  obtain ⟨j,h⟩ := rate_tiny (digit_small κ m a) (high_small cfg) κ (Scale.base κ) (κ+2) K
  refine ⟨j,fun n hn U => (budget_bound _ _ _ _ _ _ _ _).trans ?_⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (h ⟨n,hn⟩)

theorem areas (κ m a K : ℕ) :
    ∃ j, ∀ n, Scale.cutoff κ m a ≤ n → ∀ N U, N ≤ U →
      layout (dim κ n) K N U ≤ charge n U j := by
  obtain ⟨j,h⟩ := area_tiny (digit_small κ m a) K
  refine ⟨j,fun n hn N U hu => (layout_bound hu).trans ?_⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (h ⟨n,hn⟩)

def minWord (κ p m a g K n : ℕ) := inputWords n + 4*n^κ + 2*Scale.base κ +
    6*dim κ n + p + p^high p m a n +
    (n+2)^Emit.degree 0 (κ+2) (2*Scale.base κ-1) (2*Scale.base κ-1) (g+1) K

theorem words (cfg : Scale.Settings κ p m a) (g K : ℕ) :
    ∃ j, ∀ n, Scale.cutoff κ m a ≤ n → minWord κ p m a g K n ≤ (n+2)^j := by
  let N := fun n : Large κ m a => n.val
  have f : Bound N N := ⟨1,fun n => by rw [Nat.pow_one]; exact Nat.le_add_right _ _⟩
  have r := (Bound.const N 4).add ((Bound.const N 5).mul f)
  have b := (Bound.const N 4).mul (f.pow κ)
  have t := (Bound.const N 6).mul (digit_small κ m a).bound
  have h : Bound N (fun n => p ^ high p m a n.val) := ⟨2,fun n => p_high cfg n.property⟩
  have z' := (f.add (Bound.const N 2)).pow
    (Emit.degree 0 (κ+2) (2*Scale.base κ-1) (2*Scale.base κ-1) (g+1) K)
  obtain ⟨j,hj⟩ := (((((r.add b).add (Bound.const N (2*Scale.base κ))).add t).add
    (Bound.const N p)).add h).add z'
  exact ⟨j,fun n hn => hj ⟨n,hn⟩⟩

theorem register {s w : ℕ} (hs : s ≤ w) (hw : minWord κ p m a g K n ≤ w) :
    RegisterCap s w n κ (Scale.base κ) p (high p m a n) (Scale.internal κ n) ∧
    (n+2)^Emit.degree 0 (κ+2) (2*Scale.base κ-1) (2*Scale.base κ-1) (g+1) K ≤ w := by
  unfold minWord dim at hw
  exact ⟨⟨⟨hs,by omega,by omega,by omega⟩,by omega,by omega,by omega⟩, by omega⟩

end Word3.Columns
