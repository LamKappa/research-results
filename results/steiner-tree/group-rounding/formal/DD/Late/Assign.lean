import DD.Layers
import DD.Late.Tree
import DD.Budget.Clock
/-! The same incoming cap works for every possible sibling. Non-emitting
junctions can safely use this cap themselves since their turn is zero. -/
namespace DD.Late
open Price Clock KSum Finset Twig Budget
noncomputable section
theorem reserve_pos : 0 ≤ reserve := by norm_num [reserve,h,s]
theorem reserve_upper : 2*δ ≤ reserve ∧ 50/1000 ≤ reserve ∧ 0 ≤ both ∧ both ≤ reserve :=
  by norm_num [reserve,h,s,δ,both]
theorem allCaps {v : ℝ} (hv : 0 < v) :
    0 ≤ allocation v ∧ allocation v ≤ reserve := by
  refine ⟨le_max_left ..,max_le reserve_pos (max_le
    (sub_le_self _ (mass_nonneg hv)) ?_)⟩
  exact (sub_le_self _ (div_nonneg (Δ_pos _) (by norm_num))).trans reserve_upper.2.2.2

theorem ownBound {v : ℝ} (hm : 69/50 ≤ v) :
    I v + allocation v ≤ limit := by
  have l := max_mass hm
  have first : Imax ≤ limit := le_max_left ..
  have second : reserve ≤ limit := (le_max_left ..).trans (le_max_right ..)
  have third : Imax+both-(Imax-δ)/3 ≤ limit := (le_max_right ..).trans (le_max_right ..)
  have d := le_max_right 0 (I v-δ)
  change I v-δ ≤ Δ v at d
  rw [allocation,← max_add_add_left,←max_add_add_left]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

theorem smallBound {v : ℝ} (hm : I v ≤ δ) : I v + allocation v ≤ reserve := by
  have u := reserve_lower.1
  have d := Δ_pos v
  have p : 0 ≤ both := reserve_upper.2.2.1
  have x : 0 ≤ ξ := by norm_num [ξ]
  rw [allocation,←max_add_add_left,←max_add_add_left]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

def slope (m : ℝ) := if I m ≤ δ then turn' else turn
theorem slope_nn (m : ℝ) : 0 ≤ slope m := by unfold slope;split <;> norm_num [turn,turn']
theorem slope_floor (m : ℝ) : turn ≤ slope m ∧ slope m ≤ turn' := by
  unfold slope;split <;> norm_num [turn,turn']
theorem slope_budget {m : ℝ} (hm : 69/50 ≤ m) :
    slope m ≤ s-I m-allocation m-reserve := by
  rw [slope];split
  · rename_i h
    linarith [smallBound h,turn_lower.2.1]
  · linarith [ownBound hm,turn_lower.1]

variable {V ι : Type} [DecidableEq V]

def send (i j : BTree V) := inner i != inner j

def quota (m : ℝ) (i j : BTree V) :=
  if send i j then allocation m else reserve

omit [DecidableEq V] in
theorem quota_bounds {m : ℝ} (h : 0 < m) (i j : BTree V) :
    0 ≤ quota m i j ∧ quota m i j ≤ reserve := by
  rw [quota];split
  · exact allCaps h
  · exact ⟨reserve_pos,le_rfl⟩

omit [DecidableEq V] in
theorem no_turn {i j : BTree V} (h : ¬send i j) (v : V) (a b w L : ℝ) :
    cap (.fork v i a j b) w L = 0 := by
  unfold send at h
  rw [cap]
  cases x : inner i <;> cases y : inner j <;> simp [potential,x,y] at h ⊢

omit [DecidableEq V] in
theorem own_quote {m : ℝ} (hm : 69/50 ≤ m) {i j : BTree V}
    (v : V) (a b w L : ℝ) (nz : 0 ≤ cap (.fork v i a j b) w L) :
    (s-I m) * cap (.fork v i a j b) w L -
    quota m i j * cap (.fork v i a j b) w L ≥
    (slope m + reserve) * cap (.fork v i a j b) w L := by
  by_cases z : send i j
  · rw [quota,ite_eq_left z,←sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [slope_budget hm]) nz
  · rw [no_turn z];simp
end
end DD.Late
