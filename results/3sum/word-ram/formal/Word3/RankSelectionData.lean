import Word3.RankSelectorWidths
import Word3.Given
import Word3.PrepareBounds

/-! Specialize to the very preparation and canonical carry used by the
outer RAM driver. No choices of code or word degree depend on a carry. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2300
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Word3.Setup.Selection
open Ram Probe.Axes Rank.Deploy
variable {κ p m k g : ℕ} [hp : Fact p.Prime] {T : Routes.Kit κ p m k}

abbrev Case (T : Routes.Kit κ p m k) (g : ℕ) :=
  (x : Prepare.Data T g) × Carry.Pattern (Scale.internal κ x.n)

def task (u : Case T g) := job u.1 u.2
def amount (i : ℕ) (u : Case T g) := u.1.z^i

theorem dim_small (T : Routes.Kit κ p m k) (g : ℕ) :
    Tiny (Job.count (task (T:=T) (g:=g))) (fun u => (task u).dim) := by
  have short := (Source.depth_read κ (Prepare.raw T g).size).short.tiny
  have h : Tiny (Job.count (task (T:=T) (g:=g))) (fun u => Source.depth κ u.1.n) :=
    short.pull (fun u : Case T g => u.1)
  apply h.of_le
  intro u
  have n : 1 < u.1.n := (le_max_left _ _ : 2 ≤ Scale.cutoff κ m k).trans u.1.large
  dsimp only [task,job,Job.dim,Source.depth]
  exact (Scale.digit_width κ n).trans
    (Nat.mul_le_mul_left (κ+2) (Nat.le_succ ((u.1.n+2).log2+1)))

theorem copies_small (T : Routes.Kit κ p m k) (g : ℕ) :
    Tiny (Job.count (task (T:=T) (g:=g))) (fun u => u.1.copies) :=
  (Prepare.read_blocks T g).short.tiny.pull (fun u : Case T g => u.1)

private theorem increase (z a b : ℕ) (hz : 0 < z) (h : a ≤ b) : z^a ≤ z^b :=
  Nat.pow_le_pow_right hz h

theorem cell_limit (u : Case T g) :
    (task u).n*p^(task u).h ≤ amount 26604804 u := by
  unfold amount
  have h := Nat.mul_le_mul u.1.fitted.enough u.1.grid.dimensions.2.1
  rw [←pow_add] at h
  exact h.trans (increase u.1.z (Scale.reserve+(Scale.H+3)) 26604804 u.1.grid.pos (by decide))

theorem power_limit (u : Case T g) :
    (task u).power ≤ amount 26604804 u := by
  unfold amount
  have tail := u.1.grid.dimensions.2.2.2.2.2
  rw [show Scale.Y+1 = 6227201 by decide] at tail
  exact (Job.power_bound (J:=task u) u.1.grid.prefix_range.2 tail).trans
    (increase u.1.z 21395206 26604804 u.1.grid.pos (by decide))

theorem rates (T : Routes.Kit κ p m k) (g i : ℕ) (hi : 26604804 ≤ i) :
    Job.Rates (task (T:=T) (g:=g)) (amount i) := by
  let N := Job.count (task (T:=T) (g:=g))
  have tiny := copies_small T g
  have sub (u : Case T g) : amount 26604804 u ≤ amount i u := by
    unfold amount
    exact increase u.1.z 26604804 i u.1.grid.pos hi
  refine ⟨fun u => job_valid _ _,dim_small T g,
    (Tiny.const N (Scale.prefixRows p m)).mul tiny,(Tiny.const N (Scale.bandRows p m)).mul tiny,
    (Tiny.const N (Scale.tailRows p m)).mul tiny,
    fun u => (cell_limit u).trans (sub u),fun u => (power_limit u).trans (sub u),?_⟩
  obtain ⟨d,h⟩ := Job.raw_clock p (Scale.base κ) κ (2*rankOrder) N
  refine ⟨d,fun u => (h u).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ 1))⟩
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.out.pos)).trans
    ((cell_limit u).trans (sub u))

end Word3.Setup.Selection
