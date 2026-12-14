import RealT4.Claims

/-!
Connect the fair-bit primitive to the pointer machine. The cursor is the number
of draws already made. Every fresh draw advances it once. No input value can
affect which bits are used. A charge beyond the existing cell cost pays for
the draw, cursor update and loop control.
-/
namespace RealT4.Fresh
open RealT4.Machine RealT4.Machine.Phys RealT4.Schedule RealT4.Flip

abbrev Stream := ℕ → Bool
structure Generated where
  cell : Out
  cursor : ℕ
  overhead : ℕ

/-- One sequential read. -/
def toss (w : Stream) (p : ℕ) (h : Heap) : Generated :=
  ⟨emit h (.flag (w p)),p+1,1⟩

def link (a b : Generated) : Generated :=
  ⟨pay (a.cell.cost+b.cell.cost) (pairP b.cell.heap a.cell.ptr b.cell.ptr),
    b.cursor,a.overhead+b.overhead+3⟩

def word (w : Stream) : ℕ → ℕ → Heap → Generated
  | 0, p, h => ⟨emit h .nil,p,1⟩
  | n+1, p, h =>
    let x := toss w p h
    link x (word w n x.cursor x.cell.heap)

def tape (w : Stream) (n : ℕ) : ℕ → ℕ → Heap → Generated
  | 0, p, h => ⟨emit h .nil,p,1⟩
  | r+1, p, h =>
    let x := word w n p h
    link x (tape w n r x.cursor x.cell.heap)

def segment (w : Stream) (p n : ℕ) := (List.range n).map (fun i => w (p+i))
theorem segment_add (w : Stream) (p n r : ℕ) :
    segment w p (n+r) = segment w p n ++ segment w (p+n) r := by
  simp [segment,List.range_add,Function.comp_def,add_assoc]
theorem segment_cons (w : Stream) (p n : ℕ) :
    segment w p (n+1)=w p::segment w (p+1) n := by
  rw [Nat.add_comm,segment_add]
  simp [segment]

theorem chunks_cons (w : Stream) (n p r : ℕ) :
    chunks n (r+1) (segment w p (n*(r+1))) =
    segment w p n :: chunks n r (segment w (p+n) (n*r)) := by
  rw [Nat.mul_succ,Nat.add_comm (n*r) n,segment_add,chunks]
  have h : (segment w p n).length = n := by simp [segment]
  rw [List.take_left' h,List.drop_left' h]

theorem word_exact (w : Stream) (n p : ℕ) (h : Heap) :
    word w n p h=⟨load h (pack (segment w p n)),p+n,4*n+1⟩ := by
  induction n generalizing p h with
  | zero => simp [segment,word];rfl
  | succ n ih =>
    rw [word,segment_cons]
    simp only [toss,link,ih]
    congr 1
    · omega
    · omega

theorem tape_exact (w : Stream) (n r p : ℕ) (h : Heap) :
    tape w n r p h=⟨load h (pack (chunks n r (segment w p (n*r)))),p+n*r,(4*n+4)*r+1⟩ := by
  induction r generalizing p h with
  | zero => simp [tape,chunks];rfl
  | succ r ih =>
    rw [tape,chunks_cons]
    simp only [word_exact,ih,link]
    congr 1
    · ring
    · ring

theorem overhead (n r : ℕ) : (4*n+4)*r+1 ≤ 8*(n+1)*(r+1) := by nlinarith

/-- Only the required finite prefix is consulted. -/
def replay (s : List Bool) : Stream := fun i => s[i]?.getD false

theorem supply_replay {n : ℕ} {s : List Bool} (h : s ∈ space n) :
    supply n (replay s)=s := by
  have hs := ((space_ok n).2.2.2 _).mp h
  unfold supply
  apply List.ext_getElem
  · simp [hs]
  · intro j hj hj'
    rw [List.getElem_map,List.getElem_range,replay,List.getElem?_eq_getElem hj']
    rfl

end RealT4.Fresh
