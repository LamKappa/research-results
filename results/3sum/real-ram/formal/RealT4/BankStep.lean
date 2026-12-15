import RealT4.Instructions

/-! The local ALU has only two address and two row operands. It cannot
traverse a list, address the rest of the heap or read a proof object. -/
noncomputable section
namespace RealT4.Ram
open Machine Machine.Phys

inductive Update where
  | reuse (p : ℕ)
  | append (c : Cell)

def commit (H : Heap) : Update → Out
  | .reuse p => hold H p
  | .append c => emit H c

private def num : Cell → ℕ | .nat x => x | _ => 0
private def signed : Cell → ℤ | .int z => z | _ => 0
private def scalar : Cell → ℝ | .real x => x | _ => 0

/-- Unused operand slots may repeat the input row. Hardware calls this
unit on typed operands. Defaults also make the unit total. -/
def operate (i j : ℕ) (x y : Cell) : Op → Update
  | .arg => .reuse i
  | .lit n => .append (.nat n)
  | .nil => .append .nil
  | .fst => .reuse (match x with | .pair p _ => p | _ => 0)
  | .snd => .reuse (match x with | .pair _ q => q | _ => 0)
  | .pair => .append (.pair i j)
  | .tip => .append (.leaf i)
  | .child b => match x with
    | .pair p q => .reuse (if b then q else p)
    | _ => .append .nil
  | .get => match x with | .leaf p => .reuse p | _ => .reuse j
  | .empty => match x with | .nil => .append (.flag true) | _ => .append (.flag false)
  | .head => match x with | .pair p _ => .reuse p | _ => .reuse j
  | .tail => match x with | .pair _ q => .reuse q | _ => .reuse i
  | .nat op => .append (.nat (op.act (num x) (num y)))
  | .diff => .append (.int ((num x : ℤ) - num y))
  | .mag => .append (.nat (signed x).natAbs)
  | .neg => .append (.flag (decide (signed x < 0)))
  | .eqn => .append (.flag (decide (num x = num y)))
  | .ltn => .append (.flag (decide (num x < num y)))
  | .add => .append (.real (scalar x + scalar y))
  | .sub => .append (.real (scalar x - scalar y))
  | .lt => .append (.flag (decide (scalar x < scalar y)))

private theorem nRead (H : Heap) (i : ℕ) : num (H.mem i) = valN H i := by
  unfold valN; cases H.mem i <;> rfl

private theorem zRead (H : Heap) (i : ℕ) : signed (H.mem i) = valI H i := by
  unfold valI; cases H.mem i <;> rfl

private theorem rRead (H : Heap) (i : ℕ) : scalar (H.mem i) = valR H i := by
  unfold valR; cases H.mem i <;> rfl

theorem two_reads (op : Op) (H : Heap) (i j : ℕ) :
    act op H i j = commit H (operate i j (fetch (banks H i)) (fetch (banks H j)) op) := by
  rw [read,read]
  cases op <;> simp only [act,operate,commit,fstP,sndP,first,second,childP,getP,isNilP,
    headP,tailP,pairP,tipP,nRead,zRead,rRead]
  all_goals cases H.mem i <;> rfl

end RealT4.Ram
