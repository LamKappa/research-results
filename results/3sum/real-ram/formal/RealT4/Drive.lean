import RealT4.FreshBits

/-! Physical entrance for fair bits. No data-dependent or unbounded random
loop is needed. The header, raw input, random records and returned output
all contribute to the same running-time measurement. -/
noncomputable section
namespace RealT4.Fresh
open RealT4.Machine RealT4.Machine.Phys RealT4.Schedule RealT4.Flip
open RealT4.EndToEnd RealT4.Print RealT4.Board

variable {X : Type} [Fmt X]

/-- The selected height and the value list are stored first. The fresh coin
cells are then allocated by the generator. The extra counter is the draw count. -/
def startBits (h r : ℕ) (x : X) (w : Stream) : Generated :=
  let a := emit Heap.empty (.nat h)
  let b := load a.heap (pack x)
  let z := tape w h r 0 b.heap
  let d := pay (b.cost+z.cell.cost) (pairP z.cell.heap b.ptr z.cell.ptr)
  let o := pay (a.cost+d.cost) (pairP d.heap a.ptr d.ptr)
  ⟨o,z.cursor,z.overhead⟩

def fill (n : ℕ) (x : X) (w : Stream) := startBits (heightOut n) (countOut n) x w

structure Outcome where
  store : Phys.Out
  flips : ℕ
  cost : ℕ

def drive (p : RandomProgram X) (n : ℕ) (x : X) (w : Stream) : Outcome :=
  let a := fill n x w
  let o := pay a.cell.cost (execute p a.cell.heap a.cell.ptr)
  ⟨o,a.cursor,(header n).cost+a.overhead+o.cost+(answers o).cost⟩

def output (p : RandomProgram X) (n : ℕ) (x : X) (w : Stream) :=
  (answers (drive p n x w).store).data

theorem start_eq (h r : ℕ) (x : X) (w : Stream) :
    startBits h r x w =
      ⟨load Heap.empty (pack (h,x,chunks h r (segment w 0 (h*r)))),h*r,(4*h+4)*r+1⟩ := by
  simp only [startBits,tape_exact,zero_add]
  rfl

theorem fill_eq (n : ℕ) (x : X) (w : Stream) :
    fill n x w =
      ⟨load Heap.empty (pack (heightOut n,x,rows n (supply n w))),draws n,
        (4*heightOut n+4)*countOut n+1⟩ := by
  have hf : segment w 0 (heightOut n * countOut n) = supply n w := by
    simp [segment,supply,draws]
  rw [fill,start_eq,hf];rfl

theorem drive_eq (p : RandomProgram X) (n : ℕ) (x : X) (w : Stream) :
    (drive p n x w).store=randomOut p n x (supply n w) ∧
    (drive p n x w).flips=draws n ∧
    (drive p n x w).cost ≤ randomTime p n x (supply n w) := by
  have he : (drive p n x w).store=randomOut p n x (supply n w) := by
    simp only [drive,fill_eq];rfl
  refine ⟨he,?_,?_⟩
  · simp only [drive,fill_eq]
  · let z := fill n x w
    change (header n).cost+z.overhead+(drive p n x w).store.cost+
      (answers (drive p n x w).store).cost ≤ _
    rw [he]
    have h : z.overhead ≤ 8*(heightOut n+1)*(countOut n+1) := by
      unfold z
      rw [fill_eq]
      exact overhead _ _
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left h _) _) _

theorem all_streams (p : RandomProgram X) (n : ℕ) (x : X) (w v : Stream)
    (he : ∀ i < draws n, w i=v i) :
    (drive p n x w).store=(drive p n x v).store := by
  rw [(drive_eq _ _ _ _).1,(drive_eq p n x v).1,prefix_only he]

end RealT4.Fresh
