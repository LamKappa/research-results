import RP.SF165.Joint.Shift
namespace R65.Smooth
noncomputable section
open R67 R67.Closure Finset
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] [QCode X]
  {a : X → X → Prop} {y w v f : X → ℚ} {A B : Finset X} {i j k : ℕ}

def breadth : ℕ := 10^15
def length : ℕ := 10^32

theorem breadth_pos : (0:ℚ) < breadth := by norm_num [breadth]
theorem length_pos : (0:ℚ) < length := by norm_num [length]

def avg (n : ℕ) (u : ℕ → ℚ) := (∑ j ∈ range n, u j) / n
def scan (a : X → X → Prop) (y w : X → ℚ) (x : X) :=
  avg breadth fun j => see (play a y w j) x

variable {u z : ℕ → ℚ} {n : ℕ}

theorem const_avg (hn : (0:ℚ) < n) (c : ℚ) : avg n (fun _ => c) = c := by
  rw [avg,sum_const,card_range,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hn.ne']

theorem avg_le (h : ∀ j ∈ range n,u j ≤ z j) : avg n u ≤ avg n z :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_add (u z : ℕ → ℚ) (n : ℕ) :
    avg n (fun j => u j + z j) = avg n u + avg n z := by
  rw [avg,sum_add_distrib,add_div];rfl

theorem avg_sub (u z : ℕ → ℚ) (n : ℕ) :
    avg n (fun j => u j - z j) = avg n u - avg n z := by
  rw [avg,sum_sub_distrib,sub_div];rfl

theorem avg_mul (c : ℚ) (z : ℕ → ℚ) (n : ℕ) :
    avg n (fun j => c * z j) = c * avg n z := by
  rw [avg,← mul_sum,mul_div_assoc];rfl

theorem avg_sum {I : Type} (F : Finset I) (z : ℕ → I → ℚ) (n : ℕ) :
    avg n (fun j => ∑ i ∈ F,z j i) = ∑ i ∈ F,avg n (fun j => z j i) := by
  unfold avg
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  simp only [div_eq_mul_inv]

theorem shift_bound (h : ∀ j,u (j+1) ≤ z j) (h₀ : u 0 ≤ 1) (h₁ : 0 ≤ u n) :
    avg n u ≤ avg n z + 1/(n:ℚ) := by
  rw [avg,avg,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he := sum_le_sum (s:=range n) (fun j _ => h j)
  have hh : (∑ j ∈ range n, u (j+1)) + u 0 = (∑ j ∈ range n,u j) + u n :=
    (sum_range_succ' u n).symm.trans (sum_range_succ _ _)
  linarith

theorem scan_bounds (a : X → X → Prop) (y w : X → ℚ) (x : X) :
    0 ≤ scan a y w x ∧ scan a y w x ≤ 1 := by
  constructor
  · exact (const_avg breadth_pos 0).symm.trans_le (avg_le fun _ _ => see_nn _ _)
  · exact le_trans (avg_le fun _ _ => see_one _ _) (const_avg breadth_pos 1).le

theorem scan_arc {x z : X} (h : a x z) : scan a y w x ≤ scan a y w z := by
  apply avg_le
  intro j _
  by_cases he : x ∈ play a y w j
  · have ht := (played a y w j).1 _ he _ h
    simp [see,he,ht]
  rw [see,ite_eq_right he]
  exact see_nn _ _

theorem stable (hy : ∀ x,0 ≤ y x) (hm : ∀ x,w x ≤ v x + 10) (x : X) :
    scan a y w x ≤ scan a y v x + 1/(breadth:ℚ) := by
  exact shift_bound (fun j => see_le (step hy hm j) x) (see_one ..) (see_nn ..)

end
end R65.Smooth
