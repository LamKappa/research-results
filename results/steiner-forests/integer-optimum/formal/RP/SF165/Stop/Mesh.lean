import RP.SF167.Lattice
import RP.SF165.Stop.Mean

/-! An exact rational mesh for the *comparison only*. Its number of
ticks is unrestricted. Neither the mesh nor the completion is supplied
to the executable stopping branch. -/

namespace R65.Stop
noncomputable section
open Finset Clock
open scoped Classical

open R67 (OnGrid)
structure Mesh where
  den : ℕ
  pos : 0 < den
  size : ℕ

namespace Mesh
variable {g : Mesh} {x y : ℚ} {i j n : ℕ}

def step (g : Mesh) : ℚ := 1/g.den
def time (g : Mesh) (i : ℕ) : ℚ := i*g.step
def fits (g : Mesh) (x : ℚ) := OnGrid g.den x ∧ x ≤ g.time g.size
def points (g : Mesh) := range g.size
def area (g : Mesh) (f : ℕ → ℚ) := ∑ j ∈ g.points, g.step*f j
def duration (g : Mesh) (p : ℕ → Prop) := g.area fun i => mark (p i)

theorem step_pos (g : Mesh) : 0 < g.step :=
  div_pos zero_lt_one (by exact_mod_cast g.pos)

@[simp] theorem start (g : Mesh) : g.time 0 = 0 := by simp [time]
theorem next (g : Mesh) (i : ℕ) : g.time (i+1) = g.time i + g.step := by
  rw [time,time,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem nonnegative (g : Mesh) (i : ℕ) : 0 ≤ g.time i :=
  mul_nonneg (Nat.cast_nonneg _) g.step_pos.le

theorem rising (g : Mesh) : StrictMono g.time :=
  fun _ _ h => mul_lt_mul_of_pos_right (by exact_mod_cast h) g.step_pos

theorem aligned (g : Mesh) (i : ℕ) : OnGrid g.den (g.time i) := by
  refine ⟨i,?_⟩
  rw [time,step,mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast g.pos.ne'),mul_one,Int.cast_natCast]

theorem step_grid (g : Mesh) : OnGrid g.den g.step := by
  simpa [time] using g.aligned 1

theorem clearance (hx : OnGrid g.den x) (h : 0 < x) : g.step ≤ x := by
  obtain ⟨z,hz⟩ := hx
  have hd : (0:ℚ) < g.den := by exact_mod_cast g.pos
  have hp : (0:ℚ) < z := hz ▸ mul_pos h hd
  have he : (1:ℤ) ≤ z := Int.add_one_le_iff.mpr (by exact_mod_cast hp)
  rw [step,div_le_iff₀ hd,hz]
  exact_mod_cast he

theorem crossing (hx : OnGrid g.den x) : g.time i < x ↔ g.time (i+1) ≤ x := by
  rw [next]
  exact ⟨fun h => (le_sub_iff_add_le'.mp (clearance (hx.sub (g.aligned i))
    (sub_pos.mpr h))),fun h => lt_of_lt_of_le (lt_add_of_pos_right _ g.step_pos) h⟩

theorem floor (hx : OnGrid g.den x) : x < g.time (i+1) ↔ x ≤ g.time i :=
  not_le.symm.trans (not_congr (crossing hx).symm |>.trans not_lt)

theorem exact_time (hx : OnGrid g.den x) (hn : 0 ≤ x) : ∃ i, x = g.time i := by
  obtain ⟨z,hz⟩ := hx
  have he : (0:ℤ) ≤ z := by
    have hu : (0:ℚ) ≤ z := hz ▸ mul_nonneg hn (Nat.cast_nonneg _)
    exact_mod_cast hu
  refine ⟨z.toNat,?_⟩
  rw [time,step,← mul_div_assoc,mul_one,eq_div_iff (by exact_mod_cast g.pos.ne'),hz]
  exact_mod_cast (Int.toNat_of_nonneg he).symm

theorem exists_mesh (S : Finset ℚ) : ∃ g : Mesh, ∀ x ∈ S, g.fits x := by
  let d := ∏ x ∈ S, x.den
  have hd : 0 < d := prod_pos fun x _ => x.den_pos
  let b := (insert 0 S).max' (insert_nonempty _ _)
  have hg : R67.OnGrid d b := by
    have hb : b ∈ insert 0 S := max'_mem ..
    rcases mem_insert.mp hb with h|h
    · rw [h];exact R67.OnGrid.zero _
    exact (OnGrid.own b).lift (dvd_prod_of_mem _ h)
  have hu : 0 ≤ b := le_max' _ _ (mem_insert_self _ _)
  obtain ⟨n,hn⟩ := exact_time (g:=⟨d,hd,0⟩) hg hu
  refine ⟨⟨d,hd,n⟩,?_⟩
  intro x hx
  refine ⟨(OnGrid.own x).lift (dvd_prod_of_mem _ hx),?_⟩
  exact (show x ≤ b from le_max' _ _ (mem_insert_of_mem hx)).trans_eq hn

theorem duration_exact (hx : g.fits x) (hn : 0 ≤ x) :
    g.duration (fun i => g.time i < x) = x := by
  obtain ⟨n,rfl⟩ := exact_time hx.1 hn
  have hu : n ≤ g.size := g.rising.le_iff_le.mp hx.2
  unfold duration area
  have he : g.points.filter (fun i => g.time i < g.time n) = range n := by
    ext i
    simp only [points,mem_filter,mem_range,g.rising.lt_iff_lt]
    exact and_iff_right_of_imp fun h => h.trans_le hu
  simp only [mark,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul,time]

theorem area_add (g : Mesh) (f h : ℕ → ℚ) :
    g.area (fun i => f i + h i) = g.area f + g.area h := by
  simp only [area,mul_add,sum_add_distrib]

theorem area_sub (g : Mesh) (f h : ℕ → ℚ) :
    g.area (fun i => f i - h i) = g.area f - g.area h := by
  simp only [area,mul_sub,sum_sub_distrib]

theorem area_sum {X : Type} (g : Mesh) (S : Finset X) (f : X → ℕ → ℚ) :
    g.area (fun i => ∑ a ∈ S, f a i) = ∑ a ∈ S, g.area (f a) := by
  unfold area
  simp only [mul_sum]
  rw [sum_comm]

theorem area_mono {f h : ℕ → ℚ} (he : ∀ i ∈ g.points, f i ≤ h i) :
    g.area f ≤ g.area h :=
  sum_le_sum fun _ hi => mul_le_mul_of_nonneg_left (he _ hi) g.step_pos.le

end Mesh

end
end R65.Stop
