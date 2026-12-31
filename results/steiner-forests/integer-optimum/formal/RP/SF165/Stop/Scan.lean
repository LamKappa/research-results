import RP.SF165.Stop.Lift
import RP.SF165.Stop.Mesh

/-! One representative for every distinct live split is reduced by
one common tick. Equal traces can be represented by any one old edge
in the trace. This recursive process is used on the comparison only. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {b t u : ℚ}

/-- The true prizes p and raised analysis prizes q share their largest
value. Both are used on the same cut IDs. -/
structure Scan (V I : Type) where
  mesh : Mesh
  names : Finset V
  edges : Finset I
  side : I → Finset V
  root : V
  p : V → ℚ
  q : V → ℚ
  w : I → ℚ

namespace Scan
variable {a : Scan V I} {n m : ℕ}

structure Sound (a : Scan V I) : Prop where
  nested : Nested a.side a.edges
  original : Stable a.side a.edges a.names a.p a.w
  head : a.root ∈ a.names
  outside : ∀ e ∈ a.edges, a.root ∉ a.side e
  prize : ∀ x ∈ a.names, 0 ≤ a.p x ∧ a.p x ≤ a.q x ∧ a.q x ≤ a.p a.root
  cost : ∀ e ∈ a.edges, 0 ≤ a.w e
  base_grid : ∀ x ∈ a.names, a.mesh.fits (a.p x)
  high_grid : ∀ x ∈ a.names, a.mesh.fits (a.q x)
  cost_grid : ∀ e ∈ a.edges, R67.OnGrid a.mesh.den (a.w e)

def real (a : Scan V I) (n : ℕ) := dropAll a.p (a.mesh.time n)
def raised (a : Scan V I) (n : ℕ) := dropAll a.q (a.mesh.time n)
def active (a : Scan V I) (n : ℕ) := live a.names (a.real n)
def shown (a : Scan V I) (n : ℕ) := live a.names (a.raised n)

def representatives (a : Scan V I) (n : ℕ) (v : I → ℚ) :=
  Classical.choose (trace_exists a.side (live a.edges v) (a.shown n))

def residual (a : Scan V I) : ℕ → I → ℚ
  | 0 => a.w
  | n+1 => cutPrice (residual a n) a.mesh.step (a.representatives n (residual a n))

def cuts (a : Scan V I) (n : ℕ) := live a.edges (a.residual n)
def ticks (a : Scan V I) (n : ℕ) := a.representatives n (a.residual n)

omit [DecidableEq V] [DecidableEq I] in
theorem live_iff : x ∈ a.active n ↔ x ∈ a.names ∧ a.mesh.time n < a.p x := by
  simp [active,live,real,dropAll]

omit [DecidableEq V] [DecidableEq I] in
theorem shown_iff : x ∈ a.shown n ↔ x ∈ a.names ∧ a.mesh.time n < a.q x := by
  simp [shown,live,raised,dropAll]

omit [DecidableEq V] [DecidableEq I] in
theorem true_shown (h : a.Sound) (n : ℕ) : a.active n ⊆ a.shown n := by
  intro v hv
  obtain ⟨hn,hv'⟩ := live_iff.mp hv
  exact shown_iff.mpr ⟨hn,hv'.trans_le (h.prize _ hn).2.1⟩

omit [DecidableEq V] [DecidableEq I] in
theorem shown_monotone (h : n ≤ m) (a : Scan V I) : a.shown m ⊆ a.shown n := by
  intro v hv
  obtain ⟨hn,hv'⟩ := shown_iff.mp hv
  exact shown_iff.mpr ⟨hn,(a.mesh.rising.monotone h).trans_lt hv'⟩

omit [DecidableEq V] [DecidableEq I] in
theorem active_monotone (h : n ≤ m) (a : Scan V I) : a.active m ⊆ a.active n := by
  intro v hv
  obtain ⟨hn,hv'⟩ := live_iff.mp hv
  exact live_iff.mpr ⟨hn,(a.mesh.rising.monotone h).trans_lt hv'⟩

theorem traces (a : Scan V I) (n : ℕ) :
    Traces a.side (a.cuts n) (a.ticks n) (a.shown n) :=
  Classical.choose_spec (trace_exists a.side (live a.edges (a.residual n)) (a.shown n))

theorem next (a : Scan V I) (n : ℕ) :
    a.residual (n+1) = cutPrice (a.residual n) a.mesh.step (a.ticks n) := rfl

omit [DecidableEq V] [DecidableEq I] in
theorem real_next (a : Scan V I) (n : ℕ) :
    a.real (n+1) = dropAll (a.real n) a.mesh.step := by
  funext v
  rw [real,real,dropAll,dropAll,dropAll,a.mesh.next]
  ring

theorem descending (a : Scan V I) : Antitone a.cuts := by
  apply antitone_nat_of_succ_le
  intro i e he
  obtain ⟨hm,hp⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨hm,?_⟩
  rw [next,cutPrice] at hp
  split at hp <;> linarith only [hp,a.mesh.step_pos]

theorem residual_grid (h : a.Sound) (n : ℕ) (hi : i ∈ a.edges) :
    R67.OnGrid a.mesh.den (a.residual n i) := by
  induction n with
  | zero => exact h.cost_grid _ hi
  | succ n ih =>
    rw [next,cutPrice]
    split
    · exact ih.sub a.mesh.step_grid
    rw [sub_zero]
    exact ih

theorem residual_nn (h : a.Sound) (n : ℕ) (hi : i ∈ a.edges) :
    0 ≤ a.residual n i := by
  induction n with
  | zero => exact h.cost _ hi
  | succ n ih =>
    rw [next,cutPrice]
    split
    next hh =>
      apply sub_nonneg.mpr
      exact Mesh.clearance (residual_grid h n hi) (mem_filter.mp ((a.traces n).sub hh)).2
    exact sub_nonneg.mpr ih

end Scan

end
end R65.Stop.Cut
