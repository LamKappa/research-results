import RP.SF165.Supply.Roster
import RP.SF165.Supply.Menu
import RP.SF165.Supply.Rank

/-! Gross and net prizes. Only the optional pool, including its locked
members, has a two-unit cap. Displaced claims are compensated at the
full public cap before the winning order is submitted to the auction. -/
namespace R65.Supply
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P : Finset E} {h : History E} {s : Mask D → ℚ} {τ : ℚ}
    {i j : Mask D} {b : ListOf D} {x : D}

def Stated (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) :=
  ∀ i ∈ g.labels P h, 0 ≤ s i ∧ s i ≤ Cfg.R

def net (y s τ : ℚ) := max 0 (Cfg.phys*s*y-τ)
def awards (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (i : Mask D) := net (g.publicTime P h i) (s i) τ
def optional (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (i : Mask D) := net (g.publicTime P h i) (min 2 (s i)) τ
def reduced (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (i : Mask D) :=
  max 0 (s i - Cfg.R * Pricing.fraction g P h i)
def alternate (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (i : Mask D) := net (g.publicTime P h i) (reduced g P h s i) τ
def chargeBack (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :=
  Cfg.phys * Cfg.R * (Pricing.fraction g P h i * g.publicTime P h i)

def flexible (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ)
    (i : Mask D) := Pricing.priority g P h i = true ∧ s i < Cfg.r

theorem net_mono {y r r' : ℚ} (hy : 0 ≤ y) (hr : r ≤ r') : net y r τ ≤ net y r' τ :=
  max_le_max le_rfl (sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr phys_pos.le) hy) le_rfl)

theorem cap_bound {y r : ℚ} (hy : 0 ≤ y) (hs : r ≤ Cfg.R) (ht : 0 ≤ τ) :
    net y r τ ≤ Cfg.phys * Cfg.R * y :=
  max_le (mul_nonneg (by norm_num [Cfg.phys,Cfg.R]) hy) ((sub_le_self _ ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs phys_pos.le) hy))

theorem optional_le (g : Net V E D) (P : Finset E) (h : History E)
    (s : Mask D → ℚ) (τ : ℚ) (i : Mask D) :
    optional g P h s τ i ≤ awards g P h s τ i :=
  net_mono (g.public_nn ..) (min_le_right ..)

theorem optional_cap (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ)
    (ht : 0 ≤ τ) (i : Mask D) : optional g P h s τ i ≤ g.publicTime P h i := by
  refine max_le (g.public_nn ..) ((sub_le_self _ ht).trans ?_)
  apply mul_le_of_le_one_left (g.public_nn ..)
  exact (mul_le_mul_of_nonneg_left (min_le_left ..) phys_pos.le).trans
    (by norm_num [Cfg.phys])

theorem alternate_le (hh : g.Progress P g.cost h) (hs : Stated g P h s)
    (hi : i ∈ g.labels P h) (hv : flexible g P h s i) :
    alternate g P h s τ i ≤ optional g P h s τ i := by
  have hx : reduced g P h s i ≤ s i := max_le (hs i hi).1
    (sub_le_self _ (mul_nonneg (by norm_num [Cfg.R]) (Pricing.exposure_fraction hh hi).1))
  exact net_mono (g.public_nn ..) (le_min (hx.trans (hv.2.le.trans
    (by norm_num [Cfg.r]))) hx)

theorem restore (ht : 0 ≤ τ) (hs : 0 < alternate g P h s τ i) :
    alternate g P h s τ i + chargeBack g P h i ≤ awards g P h s τ i := by
  let y := g.publicTime P h i
  let f := Pricing.fraction g P h i
  have h₁ : 0 < Cfg.phys*max 0 (s i-Cfg.R*f)*y-τ :=
    (lt_max_iff.mp hs).resolve_left (lt_irrefl _)
  have h₂ : 0 < s i-Cfg.R*f := by
    by_contra! hn
    rw [max_eq_left hn,mul_zero,zero_mul] at h₁
    exact h₁.not_ge (sub_nonpos.mpr ht)
  unfold awards alternate net reduced chargeBack
  rw [max_eq_right h₁.le,max_eq_right h₂.le]
  exact le_trans (by ring_nf; exact le_rfl :
    Cfg.phys*(s i-Cfg.R*Pricing.fraction g P h i)*g.publicTime P h i-τ+
      Cfg.phys*Cfg.R*(Pricing.fraction g P h i*g.publicTime P h i)
        ≤ Cfg.phys*s i*g.publicTime P h i-τ) (le_max_right ..)

theorem reduced_grid (hi : i ∈ g.labels P h) (hp : Pricing.priority g P h i=true) :
    reduced g P h s i*g.publicTime P h i =
      max 0 (s i*g.publicTime P h i-Cfg.R*(2*g.lastVisit P h i-g.publicTime P h i)) := by
  rw [reduced,max_mul_of_nonneg _ _ (g.public_nn ..),zero_mul,sub_mul,
    mul_assoc, Pricing.exposure_time hi hp]

variable [DecidableEq D] [QCode D]

def table (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (b : ListOf D) (full : Bool) (i : Mask D) : Sale.Menu D :=
  ⟨b.packet i,
    if full=true ∧ flexible g P h s i then
      ((univ : Finset D).filter fun d => i d≠0).serial else [],
    max 0 (optional g P h s τ i-alternate g P h s τ i),le_max_left ..⟩

variable {full : Bool}

omit [DecidableEq D] in
theorem table_mode :
    some x ∈ (table g P h s τ b full i).choices ↔
    full=true ∧ flexible g P h s i ∧ i x≠0 := by
  rw [Sale.Menu.single]
  unfold table
  split
  next he => simp [he.1,he.2]
  next he => simp only [List.not_mem_nil,false_iff]; tauto

omit [DecidableEq D] in
theorem full_pay (i : Mask D) :
    optional g P h s τ i - (table g P h s τ b full i).fee none =
      optional g P h s τ i := sub_zero _

omit [DecidableEq D] in
theorem alt_pay (hh : g.Progress P g.cost h) (hs : Stated g P h s)
    (hi : i ∈ g.labels P h) (hv : flexible g P h s i) :
    optional g P h s τ i - (table g P h s τ b full i).fee (some x) =
      alternate g P h s τ i := by
  change _ - max 0 (_ - _) = _
  rw [max_eq_right (sub_nonneg.mpr (alternate_le hh hs hi hv)),sub_sub_cancel]

end
end R65.Supply
