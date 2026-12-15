import RealT4.RAM

/-! Sparse RAM tables. No full-universe initialization, neither sorting nor a free
associative oracle. The low h bits of a word select a path of length h. -/
namespace RealT4.Machine.Tree

variable {Y : Type}

def fetch : ℕ → ℕ → Tree Y → Y → Y
  | 0, _, t, d => t.get d
  | h+1, j, t, d => fetch h (j/2) (if j%2=0 then t.left else t.right) d

def write : ℕ → ℕ → Y → Tree Y → Tree Y
  | 0, _, y, _ => .tip y
  | h+1, j, y, t =>
    if j%2=0 then .node (write h (j/2) y t.left) t.right
    else .node t.left (write h (j/2) y t.right)

@[simp] theorem fetch_empty (h j : ℕ) (d : Y) : fetch h j .empty d = d := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih => simp [fetch,left,right,ih]

theorem fetch_write {h i j : ℕ} (hi : i < 2^h) (hj : j < 2^h) (t : Tree Y) (d y : Y) :
    fetch h i (write h j y t) d = if i=j then y else fetch h i t d := by
  induction h generalizing i j t with
  | zero =>
    simp only [pow_zero] at hi hj
    simp [fetch, write, get, show i=j by omega]
  | succ h ih =>
    rw [pow_succ] at hi hj
    have e := ih (i:=i/2) (j:=j/2) (by omega) (by omega)
    simp only [fetch, write]
    by_cases he : i%2=0 <;> by_cases hj : j%2=0
    · simp [he,hj,left,e,show (i/2=j/2) ↔ i=j by omega]
    · simp [he,hj,left,show i≠j by omega]
    · simp [he,hj,right,show i≠j by omega]
    · simp [he,hj,right,e,show (i/2=j/2) ↔ i=j by omega]

abbrev Trail (Y : Type) := List (ℕ × Tree Y)
abbrev Zipper (Y : Type) := ℕ × Tree Y × Trail Y

def descend (z : Zipper Y) : Zipper Y :=
  let j := z.1
  let t := z.2.1
  if j%2=0 then (j/2,t.left,(j,t.right)::z.2.2) else (j/2,t.right,(j,t.left)::z.2.2)

def path (z : Zipper Y) : ℕ → Zipper Y
  | 0 => z
  | i+1 => descend (path z i)
def close (t : Tree Y) (e : ℕ × Tree Y) : Tree Y :=
  if e.1%2=0 then .node t e.2 else .node e.2 t
def up (es : Trail Y) (t : Tree Y) := es.foldl close t

theorem path_shift (z : Zipper Y) (i : ℕ) : path z (i+1) = path (descend z) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg descend ih

theorem path_size (z : Zipper Y) (i : ℕ) :
    (path z i).1 ≤ z.1 ∧ (path z i).2.2.length = z.2.2.length + i := by
  induction i with
  | zero => simp [path]
  | succ i ih =>
    rw [path]
    unfold descend
    dsimp only
    split <;> simp only [List.length_cons] <;> omega

theorem path_read (z : Zipper Y) (h : ℕ) (d : Y) :
    (path z h).2.1.get d = fetch h z.1 z.2.1 d := by
  induction h generalizing z with
  | zero => rfl
  | succ h ih =>
    rw [path_shift, ih, fetch]
    unfold descend
    dsimp only
    split <;> rfl

theorem path_write (z : Zipper Y) (h : ℕ) (y : Y) :
    up (path z h).2.2 (.tip y) = up z.2.2 (write h z.1 y z.2.1) := by
  induction h generalizing z with
  | zero => rfl
  | succ h ih =>
    rw [path_shift, ih, write]
    unfold descend
    dsimp only
    split <;> rename_i e <;> simp [up, close,e]

end RealT4.Machine.Tree
