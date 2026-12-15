import RealT4.Instructions

/-! Big-step semantics of the restricted additive RAM. A node pays for
its own instructions and for exactly the activations that it executes.
The clock and high-water mark are outputs only. The bound M is a proof
index on short operands, never a test or an argument of an instruction. -/
noncomputable section
namespace RealT4.Ram
open Machine Machine.Phys

/-- A return label and five saved words (input, two temporaries, index
and limit). Entry and exit transfer these fields, adjust SP and jump.
Each row access transfers four fields. Allocation saves then advances the
frontier. Scratch operations include moves, arithmetic, tests and jumps.
Local schedules pad unused slots with register copies. -/
def localTime (reads writes ops : ℕ) :=
  2*(6+1+1) + 4*reads + (4+2)*writes + ops

/-- At most two operand decodes, sign handling, a zero-divisor test,
one ALU instruction, result selection and moves. -/
def alu := localTime 2 1 32
def guard := localTime 1 0 8
def forward := localTime 0 0 4
def retain := localTime 0 1 6
/-- Read context, inner pair, list cell and state link. The second
triplet is built after the body. -/
def stop := localTime 4 0 12
def advance := localTime 4 4 24
/-- One index and two links, increment, test and jump. -/
def iterate := localTime 0 3 12

inductive Task where
  | go (a : Block)
  | through (s b : Block) (k : ℕ)

def ctx (H : Heap) (p : ℕ) := first H p
def state (H : Heap) (p : ℕ) := second H (second H p)
def arg3 (H : Heap) (p a : ℕ) := pack3 H (ctx H p) a (state H p)
def stepArg (H : Heap) (p i q : ℕ) :=
  pack3 (H.push (.nat i)) p H.next q

/-- All operands are addressed in the current heap. All numeric ALU
outputs appear in the successor store. Projection results are addresses. -/
structure Issue (M : ℕ) (op : Op) (H : Heap) (p q : ℕ) : Prop where
  before : Fits M H
  left : p < H.next
  right : q < H.next
  after : Fits M (act op H p q).heap
  result : (act op H p q).ptr < (act op H p q).heap.next

/-- The two final naturals are RAM steps and live frame high-water mark.
'through' is the forward execution of a counted loop up to its index k.
No constructor inspects a cost, searches for a result, or unfolds data. -/
inductive Steps (M : ℕ) : Task → Heap → ℕ → Heap → ℕ → ℕ → ℕ → Prop
  | atom {op H p} (ok : Issue M op H p p) :
      Steps M (.go (.atom op)) H p (act op H p p).heap (act op H p p).ptr alu 1
  | one {op a H p J i t d}
      (child : Steps M (.go a) H p J i t d) (ok : Issue M op J i i) :
      Steps M (.go (.one op a)) H p (act op J i i).heap (act op J i i).ptr
        (t+alu) (d+1)
  | two {op a b H p J i K j t u d e}
      (left : Steps M (.go a) H p J i t d) (right : Steps M (.go b) J p K j u e)
      (ok : Issue M op K i j) :
      Steps M (.go (.two op a b)) H p (act op K i j).heap (act op K i j).ptr
        (t+u+alu) (max d e+1)
  | test {c a b H p J i K j t u d e}
      (check : Steps M (.go c) H p J i t d)
      (take : Steps M (.go (if valB J i then a else b)) J p K j u e) :
      Steps M (.go (.test c a b)) H p K j (t+u+guard) (max d e+1)
  | thenDo {a b H p J i K j t u d e}
      (first : Steps M (.go a) H p J i t d) (last : Steps M (.go b) J i K j u e) :
      Steps M (.go (.thenDo a b)) H p K j (t+u+forward) (max d e+1)
  | keep {a b H p J i K j t u d e}
      (first : Steps M (.go a) H p J i t d)
      (last : Steps M (.go b) (J.push (.pair p i)) J.next K j u e) :
      Steps M (.go (.keep a b)) H p K j (t+u+retain) (max d e+1)
  | done {a H p} (fit : Fits M H) (addr : p < H.next)
      (empty : ∀ i j, H.mem (restPtr H p) ≠ .pair i j) :
      Steps M (.go (.walk a)) H p H (state H p) stop 1
  | next {a H p x y J i K j t u d e} (fit : Fits M H) (addr : p < H.next)
      (cell : H.mem (restPtr H p) = .pair x y)
      (body : Steps M (.go a) (arg3 H p x).heap (arg3 H p x).ptr J i t d)
      (tail : Steps M (.go (.walk a)) (pack3 J (ctx H p) y i).heap
        (pack3 J (ctx H p) y i).ptr K j u e) :
      Steps M (.go (.walk a)) H p K j (t+u+advance) (max d e+1)
  | beginLoop {s b H p J i t d} (init : Steps M (.go s) H p J i t d) :
      Steps M (.through s b 0) H p J i t d
  | more {s b k H p J i K j t u d e}
      (prior : Steps M (.through s b k) H p J i t d) (short : k+1 ≤ M)
      (body : Steps M (.go b) (stepArg J p k i).heap (stepArg J p k i).ptr K j u e) :
      Steps M (.through s b (k+1)) H p K j (t+u+iterate) (max d e+1)
  | count {n s b H p J i K j t u d e}
      (bound : Steps M (.go n) H p J i t d)
      (passes : Steps M (.through s b (valN J i)) J p K j u e) :
      Steps M (.go (.count n s b)) H p K j (t+u+guard) (max d e+1)

theorem Steps.stack {M task H p J i t d} (h : Steps M task H p J i t d) :
    6*d ≤ t := by
  induction h <;> first | assumption | simp only [alu,guard,forward,retain,stop,advance,iterate,localTime] at *; omega

end RealT4.Ram
