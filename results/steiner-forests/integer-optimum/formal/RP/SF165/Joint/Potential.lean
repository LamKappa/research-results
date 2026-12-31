import RP.SF165.Joint.Window
namespace R65.Smooth
noncomputable section
open R67 R67.Closure Finset
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] [QCode X]
  {a : X → X → Prop} {y w v f : X → ℚ} {A B : Finset X} {i j k : ℕ}

def load (y w : X → ℚ) (A : Finset X) := ∑ x ∈ A, y x * w x
def total (y : X → ℚ) := ∑ x, y x
def phi (a : X → X → Prop) (y w : X → ℚ) :=
  avg breadth fun j => worth (score y w j) (play a y w j)

theorem start (a : X → X → Prop) (hy : ∀ x,0 ≤ y x) :
    phi a y (fun _ => 0) ≤ 0 := by
  refine le_trans (avg_le ?_) (const_avg breadth_pos 0).le
  intro j _
  apply sum_nonpos
  intro x _
  exact mul_nonpos_of_nonneg_of_nonpos (hy x)
    (sub_nonpos.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))

theorem behind (hy : ∀ x,0 ≤ y x) (hA : Closed a A) :
    load y w A - 10*breadth*total y ≤ phi a y w := by
  refine (const_avg breadth_pos _).symm.trans_le (avg_le ?_)
  intro j hj
  refine le_trans ?_ ((played a y w j).2 _ hA).1
  have ht : (j:ℚ) ≤ breadth := by exact_mod_cast (mem_range.mp hj).le
  have hu : (∑ x ∈ A,y x) ≤ total y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hy _
  have hn : 10*(j:ℚ)*(∑ x ∈ A,y x) ≤ 10*(breadth:ℚ)*total y := by
    apply mul_le_mul _ hu (sum_nonneg fun _ _ => hy _) (by positivity)
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have he : worth (score y w j) A = load y w A - 10*j*(∑ x ∈ A,y x) := by
    unfold worth load score
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact sub_le_sub_left hn _

omit [Fintype X] [QCode X] [DecidableEq X] in
theorem step_score (y w v : X → ℚ) (A : Finset X) (j : ℕ) :
    worth (score y (fun x => w x + v x) j) A =
    worth (score y w j) A + (∑ x ∈ A,y x * v x) := by
  unfold worth score
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

omit [QCode X] in
theorem by_cell (w : X → ℚ) (A : Finset X) :
    (∑ x ∈ A,w x) = ∑ x,w x * see A x := by
  simp only [see,mul_ite,mul_one,mul_zero,← sum_filter]
  simp

theorem integral (a : X → X → Prop) (y v w : X → ℚ) :
    avg breadth (fun j => ∑ x ∈ play a y w j, y x*v x) =
      ∑ x,y x*v x * scan a y w x := by
  unfold scan
  conv_lhs =>
    arg 2
    ext j
    rw [by_cell]
  rw [avg_sum]
  exact sum_congr rfl fun _ _ => avg_mul ..

theorem progress (a : X → X → Prop) (y v w : X → ℚ) :
    phi a y (fun x => w x + v x) ≤
      phi a y w + ∑ x,y x*v x*scan a y (fun z => w z+v z) x := by
  rw [← integral]
  unfold phi
  rw [← avg_add]
  apply avg_le
  intro j _
  rw [step_score]
  exact add_le_add ((played a y w j).2 _
    (played a y (fun z => w z+v z) j).1).1 le_rfl

end
end R65.Smooth
