import Word3.RankConstruction

/-!
Materialized version of the polynomial row generator. Intermediate field
elements are vectors, and repeated composition does not repeatedly evaluate
a nested function at a single coordinate. The natural-number component counts
the prime-field products in the dot products only. It is not a RAM step count.
-/

namespace Word3.Rank
namespace Rows
open Finset

variable {p a d K n : ℕ} [hp : Fact p.Prime] {A : Type}

abbrev Vec (p n : ℕ) := Vector (ZMod p) n

def read (x : Vector A n) (i : Fin n) : A := x[i.val]

@[simp] theorem read_ofFn (v : Fin n → A) (i : Fin n) :
    read (Vector.ofFn v) i = v i := by simp [read]

omit hp in
theorem read_vec (x : Dig p n) : read (Vector.ofFn x) = x := funext (read_ofFn x)

def tabulate (f : Fin n → A × ℕ) : Vector A n × ℕ :=
  let arr := Vector.ofFn f
  (Vector.ofFn fun i => (read arr i).1, ∑ i, (read arr i).2)

@[simp] theorem read_tabulate (f : Fin n → A × ℕ) (i : Fin n) :
    read (tabulate f).1 i = (f i).1 := by simp [tabulate]

@[simp] theorem tabulate_count (f : Fin n → A × ℕ) :
    (tabulate f).2 = ∑ i, (f i).2 := by simp [tabulate]

def dot (x y : Dig p n) : ZMod p × ℕ :=
  ∑ i, (x i * y i, 1)

theorem dot_value (x y : Dig p n) : (dot x y).1 = ∑ i, x i * y i := by
  simp [dot,Prod.fst_sum]

@[simp] theorem dot_count (x y : Dig p n) : (dot x y).2 = n := by
  simp [dot,Prod.snd_sum]

def timesX (b v : Vec p a) : Vec p a × ℕ :=
  tabulate fun j => dot (read v) (fun i => shiftColumn (read b) i j)

theorem timesX_value (b v : Vec p a) :
    read (timesX b v).1 = shift (read b) (read v) := by
  funext j
  rw [timesX,read_tabulate,dot_value,shift,Finset.sum_apply]
  rfl

@[simp] theorem timesX_count (b v : Vec p a) :
    (timesX b v).2 = a*a := by simp [timesX]

def loop (f : A → A × ℕ) (v : A) : ℕ → A × ℕ
  | 0 => (v,0)
  | m+1 =>
    let curr := loop f v m
    let next := f curr.1
    (next.1,curr.2 + next.2)

theorem loop_count (f : A → A × ℕ) (v : A) (m : ℕ) {c : ℕ}
    (hc : ∀ y, (f y).2 ≤ c) : (loop f v m).2 ≤ m*c := by
  induction m with
  | zero => simp [loop]
  | succ m ih =>
    rw [loop,Nat.succ_mul]
    exact Nat.add_le_add ih (hc _)

omit hp in
theorem loop_value (f : Vec p a → Vec p a × ℕ) (g : Dig p a → Dig p a)
    (h : ∀ y, read (f y).1 = g (read y)) (v : Vec p a) (m : ℕ) :
    read (loop f v m).1 = g^[m] (read v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [loop,Function.iterate_succ_apply']
    exact (h _).trans (congrArg g ih)

def multiply (b u v : Vec p a) : Vec p a × ℕ :=
  let shifts := tabulate fun i : Fin a => loop (timesX b) v i.val
  let z := tabulate fun j : Fin a =>
    dot (read u) (fun i => read (read shifts.1 i) j)
  (z.1,shifts.2 + z.2)

theorem multiply_value (b u v : Vec p a) :
    read (multiply b u v).1 = extMul (read b) (read u) (read v) := by
  funext j
  simp only [multiply,read_tabulate,dot_value,loop_value _ _ (timesX_value b),
    extMul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

omit hp in
def multiplyProducts (a : ℕ) := a*(a*(a*a)) + a*a

theorem multiply_count (b u v : Vec p a) : (multiply b u v).2 ≤ multiplyProducts a := by
  simp only [multiply,tabulate_count,dot_count,multiplyProducts]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _ : Fin a, a*(a*a) := by
        apply sum_le_sum
        intro i _
        exact (loop_count _ _ _ (fun y => (timesX_count b y).le)).trans
          (Nat.mul_le_mul_right _ i.isLt.le)
      _ = _ := by simp
  · simp

def coefficients (ha : 0 < a) (b u v : Vec p a) (d : ℕ) : Vec p d × ℕ :=
  tabulate fun i : Fin d =>
    let curr := loop (multiply b u) v i.val
    (read curr.1 ⟨0,ha⟩,curr.2)

theorem coefficients_value (ha : 0 < a) (b u v : Vec p a) (i : Fin d) :
    read (coefficients ha b u v d).1 i = coefficient ha (read b) (read u) (read v) i.val := by
  simp only [coefficients, read_tabulate, loop_value _ _ (multiply_value b u),coefficient]

theorem coefficients_count (ha : 0 < a) (b u v : Vec p a) (d : ℕ) :
    (coefficients ha b u v d).2 ≤ d*(d*multiplyProducts a) := by
  simp only [coefficients,tabulate_count]
  calc
    _ ≤ ∑ _ : Fin d, d*multiplyProducts a := by
      apply sum_le_sum
      intro i _
      exact (loop_count _ _ _ (multiply_count b u)).trans (Nat.mul_le_mul_right _ i.isLt.le)
    _ = _ := by simp

def asRow (u : Vec p d) : Row p d where
  toFun x := (dot x (read u)).1
  map_add' x y := by simp [dot_value,add_mul,sum_add_distrib]
  map_smul' a x := by simp [dot_value,mul_sum,mul_assoc]

def table (p d K : ℕ) [Fact p.Prime] : List (Index p d K × (Vec p d × ℕ)) :=
  let b := Vector.ofFn (selectedModulus p d K)
  (order p d K).map fun uv =>
    (uv,coefficients (degree_pos p d K) b (Vector.ofFn uv.1) (Vector.ofFn uv.2) d)

theorem table_exact (p d K : ℕ) [Fact p.Prime] :
    (table p d K).map (fun entry => (entry.1,asRow entry.2.1)) =
      (order p d K).map (fun i => (i,menu p d K i)) := by
  rw [table,List.map_map]
  apply List.map_congr_left
  intro uv _
  apply Prod.ext
  · rfl
  apply LinearMap.ext
  intro x
  change (dot x (read (coefficients _ _ _ _ d).1)).1 = _
  rw [dot_value]
  change _ = ∑ i, x i * coefficient (degree_pos p d K)
    (selectedModulus p d K) uv.1 uv.2 i.val
  apply sum_congr rfl
  intro i _
  rw [coefficients_value,read_vec,read_vec,read_vec]

theorem table_count (p d K : ℕ) [Fact p.Prime] :
    ((table p d K).map fun entry => entry.2.2).sum ≤
      (p*fieldSizeTarget p d K)^2 * (d*(d*multiplyProducts (extensionDegree p d K))) := by
  let c := d*(d*multiplyProducts (extensionDegree p d K))
  have h (e) (he : e ∈ table p d K) : e.2.2 ≤ c := by
    obtain ⟨uv,_,rfl⟩ := List.mem_map.mp he
    exact coefficients_count _ _ _ _ _
  calc
    _ ≤ ((table p d K).map (fun _ => c)).sum := List.sum_le_sum h
    _ = (order p d K).length * c := by simp [List.sum_replicate,table,Function.comp_def]
    _ ≤ _ := Nat.mul_le_mul_right _ (order_bound _ _ _)

end Rows
end Word3.Rank
