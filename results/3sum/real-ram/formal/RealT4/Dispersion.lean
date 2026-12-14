import RealT4.Density

/-! The small-scale estimate counts positions, including all repetitions.
Halving a closed interval twice never loses a position at the shared endpoint. -/
noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Probability

def cluster (g : Grid) (r : Window) (L U : ℝ) :=
  (members g r).countP (fun p => decide (L ≤ val g r p ∧ val g r p ≤ U))

def Sparse (g : Grid) (a : Axis) (r : Window) (t : ℝ) :=
  65536*strictPairs g a r t < count g r * count g r

variable {g : Grid} {a : Axis} {r : Window} {t L U : ℝ}

theorem sparse_base (v : OK g a r) (s : Sparse g a r t) (h : U-L < t) :
    256*cluster g r L U < count g r := by
  let f := fun p => decide (L ≤ val g r p ∧ val g r p ≤ U)
  let l := (members g r).filter f
  have all : ∀ x ∈ l, ∀ y ∈ l, dist g a r.1 x y < t := by
    intro x hx y hy
    obtain ⟨xa,xb⟩ := List.mem_filter.mp hx
    obtain ⟨ya,yb⟩ := List.mem_filter.mp hy
    have x₀ : L ≤ value g r.1 x ∧ value g r.1 x ≤ U := of_decide_eq_true xb
    have y₀ : L ≤ value g r.1 y ∧ value g r.1 y ≤ U := of_decide_eq_true yb
    exact v.geom.small_dist (within xa) (within ya) (by linarith) (by linarith)
  have h₀ := dense_subset (l:=l) List.filter_sublist all
  have hs := (Nat.mul_le_mul_left 65536 h₀).trans_lt s
  have he : cluster g r L U=l.length := List.countP_eq_length_filter
  rw [he]
  by_contra hh
  have hge := le_of_not_gt hh
  have := Nat.mul_le_mul hge hge
  apply (not_le.mpr hs)
  exact this.trans_eq (by ring)

theorem cover_two (g : Grid) (r : Window) (L M U : ℝ) :
    cluster g r L U ≤ cluster g r L M + cluster g r M U := by
  unfold cluster
  rw [count_eq,count_eq,count_eq,←total_sum]
  apply total_le
  intro x _
  simp only [unit,decide_eq_true_eq]
  split_ifs <;> first | omega | grind

theorem sparse_interval (v : OK g a r) (s : Sparse g a r t) (k : ℕ)
    (L U : ℝ) (he : U-L < (2:ℝ)^k*t) :
    256*cluster g r L U < 2^k*count g r := by
  induction k generalizing L U with
  | zero =>
    rw [pow_zero,one_mul] at he ⊢
    exact sparse_base v s he
  | succ k ih =>
    rw [pow_succ] at he
    have h₁ := ih L ((L+U)/2) (by linarith)
    have h₂ := ih ((L+U)/2) U (by linarith)
    have h₃ := cover_two g r L ((L+U)/2) U
    rw [pow_succ, Nat.mul_right_comm]
    omega

theorem cluster_full (g : Grid) (r : Window) :
    cluster g r (lower g r) (upper g r) = count g r := by
  apply List.countP_eq_length.mpr
  intro x hx
  obtain ⟨_,ha,hb⟩ := member.mp hx
  exact decide_eq_true ⟨ha.le,hb.le⟩

/-- The strict-pair bound implies the guard on the threshold.
The counting function may have large jumps. -/
theorem Sparse.fits (s : Sparse g a r t) (v : OK g a r) :
    128*t ≤ width g r := by
  by_contra hf
  have hh := sparse_interval v s 7 (lower g r) (upper g r)
    (show width g r < (2:ℝ)^7*t by norm_num;exact lt_of_not_ge hf)
  rw [cluster_full,show (2:ℕ)^7=128 by decide] at hh
  omega

theorem Sparse.sixteen (s : Sparse g a r t) (v : OK g a r) (ht : 0<t)
    (he : U-L ≤ 16*t) : 8*cluster g r L U < count g r := by
  have hh := sparse_interval v s 5 L U (by norm_num;linarith)
  rw [show (2:ℕ)^5=32 by decide] at hh
  omega

end RealT4.Det
