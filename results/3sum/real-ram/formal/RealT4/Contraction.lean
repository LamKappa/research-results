import RealT4.PickCompiler

/-! A bound with arbitrary multiplicity. We draw one uniform position.
On a miss the entire tie class of the pivot is discarded. -/
namespace RealT4.Probability

variable {A B : Type}

def unit (p : Bool) := if p then (1:ℕ) else 0

theorem total_sum (xs : List A) (f g : A → ℕ) :
    total xs (fun a => f a + g a) = total xs f + total xs g := List.sum_map_add

theorem total_const (xs : List A) (n : ℕ) : total xs (fun _ => n)=xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem total_scale (xs : List A) (n : ℕ) (f : A → ℕ) :
    total xs (fun a => n*f a)=n*total xs f := List.sum_map_mul_left _ _ _
theorem total_right (xs : List A) (n : ℕ) (f : A → ℕ) :
    total xs (fun a => f a*n)=total xs f*n := List.sum_map_mul_right _ _ _

theorem total_le {xs : List A} {f g : A → ℕ} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [total_cons,total_cons]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem total_exchange (xs : List A) (ys : List B) (f : A → B → ℕ) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih => simp only [total_cons,ih,total_sum]

theorem total_map (xs : List A) (f : A → B) (g : B → ℕ) :
    total (xs.map f) g=total xs (fun x => g (f x)) := by simp [total,Function.comp_def]

theorem total_perm {xs ys : List A} (h : xs.Perm ys) (f : A → ℕ) :
    total xs f=total ys f := (h.map f).sum_eq

theorem count_eq (xs : List A) (p : A → Bool) :
    xs.countP p = total xs (fun x => unit (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.countP_cons,ih,total_cons,add_comm];rfl

noncomputable section

def keep (v : A → ℝ) (c : ℝ) (a b : A) : Bool :=
  decide ((v a < c ∧ v a < v b) ∨ (c < v a ∧ v b < v a))
def leftOf (v : A → ℝ) (c : ℝ) (a : A) := unit (decide (v a < c))
def rightOf (v : A → ℝ) (c : ℝ) (a : A) := unit (decide (c < v a))

theorem opposite (v : A → ℝ) (c : ℝ) (a b : A) :
    unit (keep v c a b) + unit (keep v c b a) ≤
    1+leftOf v c a*rightOf v c b+rightOf v c a*leftOf v c b := by
  unfold unit keep leftOf rightOf
  simp only [unit,decide_eq_true_eq]
  split_ifs <;> first | omega | grind

theorem separated (v : A → ℝ) (c : ℝ) (xs : List A) :
    total xs (leftOf v c) + total xs (rightOf v c) ≤ xs.length := by
  have h : total xs (fun a => leftOf v c a+rightOf v c a) ≤ total xs (fun _ => 1) := by
    apply total_le
    intro x _
    simp only [leftOf,rightOf,unit,decide_eq_true_eq]
    split_ifs <;> first | omega | linarith
  simpa [total_sum,total_const] using h

theorem three_quarters (v : A → ℝ) (c : ℝ) (xs : List A) :
    4 * total xs (fun a => xs.countP (keep v c a)) ≤ 3*xs.length*xs.length := by
  let f := fun a b => unit (keep v c a b)
  let l := leftOf v c
  let r := rightOf v c
  have h : total xs (fun a => total xs (fun b => f a b+f b a)) ≤
      total xs (fun a => total xs (fun b => 1+l a*r b+r a*l b)) :=
    total_le (fun a _ => total_le (fun b _ => opposite v c a b))
  have sum_id : total xs (fun a => total xs (fun b => f b a)) =
      total xs (fun a => total xs (f a)) := (total_exchange xs xs f).symm
  have he : 2*total xs (fun a => total xs (f a)) ≤
      xs.length*xs.length + total xs l*total xs r + total xs r*total xs l := by
    simp only [total_sum,total_const,total_scale,total_right,Nat.mul_one] at h
    rw [two_mul]
    exact le_trans (by rw [sum_id]) h
  have hs : total xs l + total xs r ≤ xs.length := separated _ _ _
  have ht : 4*total xs l*total xs r ≤ xs.length*xs.length := by
    rcases le_total (total xs l) (total xs r) with a|a <;>
      nlinarith [Nat.mul_le_mul hs hs]
  simp_rw [count_eq]
  change 4*total xs (fun a => total xs (f a)) ≤ _
  nlinarith

end
end RealT4.Probability
