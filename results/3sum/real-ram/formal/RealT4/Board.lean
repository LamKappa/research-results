import RealT4.Cartesian

noncomputable section
namespace RealT4.Board
open RealT4.Circuit RealT4.Ordered

abbrev Pt := ℕ × ℕ
abbrev Row (A : Type) := Pt × A
abbrev Axis := Vec Item
/-- (number of blocks, block size), positive scale, left and right sorted arrays. -/
abbrev Grid := Pt × ℝ × Axis × Axis

def blocks (g : Grid) := g.1.1
def side (g : Grid) := g.1.2
def tick (g : Grid) := g.2.1
def left (g : Grid) := g.2.2.1
def right (g : Grid) := g.2.2.2
def axis (g : Grid) (r : Bool) := if r then right g else left g
def off (g : Grid) (i k : ℕ) := i*side g+k
def clamp (x n : ℕ) := if x<n then x else n-1
def access (v : Axis) (j : ℕ) : Item := get v (clamp j v.2.1) zeroItem
def take (g : Grid) (r : Bool) (i k : ℕ) : Item := access (axis g r) (off g i k)
def realAt (g : Grid) (r : Bool) (i k : ℕ) := (take g r i k).1
def value (g : Grid) (c x : Pt) :=
  realAt g false c.1 x.1 + realAt g true c.2 x.2
def witness (g : Grid) (c x : Pt) : Pt :=
  ((take g false c.1 x.1).2,(take g true c.2 x.2).2)

def square (d : ℕ) : List Pt := List.range d ×ˢ List.range d
def fixedRows (g : Grid) : List Pt := List.range (blocks g) ×ˢ List.range (side g)
def rows (g : Grid) : List (Row ℕ) := fixedRows g ×ˢ List.range (side g)
def double (g : Grid) : List (Row Pt) := fixedRows g ×ˢ square (side g)
def fine (n : ℕ) (p : Pt) := p.1 < n ∧ p.2 < n

@[simp] theorem square_mem {n : ℕ} {p : Pt} : p ∈ square n ↔ fine n p := by
  obtain ⟨a,b⟩ := p
  simp [square,fine]

@[simp] theorem square_len (n : ℕ) : (square n).length = n*n := by
  simp [square,List.length_product]

theorem square_nd (n : ℕ) : (square n).Nodup := List.nodup_range.product List.nodup_range

@[simp] theorem fixed_mem {g : Grid} {p : Pt} :
    p ∈ fixedRows g ↔ p.1 < blocks g ∧ p.2 < side g := by
  obtain ⟨x,y⟩ := p; simp [fixedRows]
@[simp] theorem fixed_len (g : Grid) : (fixedRows g).length = blocks g*side g := by
  simp [fixedRows,List.length_product]
theorem fixed_nd (g : Grid) : (fixedRows g).Nodup := List.nodup_range.product List.nodup_range

@[simp] theorem rows_mem {g : Grid} {p : Row ℕ} :
    p ∈ rows g ↔ (p.1.1 < blocks g ∧ p.1.2<side g) ∧ p.2<side g := by
  obtain ⟨a,b⟩ := p; simp [rows,List.mem_product]
@[simp] theorem rows_len (g : Grid) : (rows g).length = blocks g*side g*side g := by
  simp [rows,List.length_product]
@[simp] theorem double_mem {g : Grid} {p : Row Pt} :
    p ∈ double g ↔ (p.1.1 < blocks g ∧ p.1.2<side g) ∧ fine (side g) p.2 := by
  obtain ⟨a,b⟩ := p; simp [double,List.mem_product]
@[simp] theorem double_len (g : Grid) :
    (double g).length = blocks g*side g*(side g*side g) := by simp [double,List.length_product]

def gap (g : Grid) (r : Bool) (i k p : ℕ) : ℝ :=
  realAt g r i k - realAt g r i p
def gapRec (g : Grid) (r : Bool) (x : Row ℕ) : Item :=
  (gap g r x.1.1 x.2 x.1.2,0)

def deltas (g : Grid) := (rows g).map (gapRec g false) ++ (rows g).map (gapRec g true)

theorem gap_in {g : Grid} (r : Bool) {i k p : ℕ}
    (hi : i < blocks g) (hk : k < side g) (hp : p < side g) :
    occurs (deltas g) (gap g r i k p) := by
  have h : ((i,p),k) ∈ rows g := rows_mem.mpr ⟨⟨hi,hp⟩,hk⟩
  have e : gapRec g r ((i,p),k) ∈ (rows g).map (gapRec g r) := List.mem_map_of_mem h
  exact ⟨gapRec g r ((i,p),k), List.mem_append.mpr (by cases r; exact Or.inl e; exact Or.inr e), rfl⟩

theorem val_lt (g : Grid) (c x y : Pt) :
    value g c x < value g c y ↔
      gap g false c.1 x.1 y.1 < gap g true c.2 y.2 x.2 := by
  unfold value gap;constructor <;>intro <;>linarith

theorem val_le (g : Grid) (c x y : Pt) :
    value g c x ≤ value g c y ↔
      gap g false c.1 x.1 y.1 ≤ gap g true c.2 y.2 x.2 := by
  unfold value gap;constructor <;>intro <;>linarith

end RealT4.Board
