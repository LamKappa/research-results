import RealT4.PhysicalRun

/-! First-order control trees for the RAM in Sections 2 and 12. No type,
encoder, trajectory, heap predicate or clock occurs in the operands. -/
noncomputable section
namespace RealT4.Ram
open Machine Machine.Phys

/-- Four parallel banks. The sign is part of the finite tag. -/
inductive Tag where | nat | pos | neg | real | yes | no | nil | leaf | pair

structure Row where
  tag : Tag
  a : ℕ := 0
  b : ℕ := 0
  x : ℝ := 0

def fields : Cell → Row
  | .nat a => {tag := .nat, a}
  | .int z => {tag := if z < 0 then .neg else .pos, a := z.natAbs}
  | .real x => {tag := .real, x}
  | .flag v => {tag := if v then .yes else .no}
  | .nil => {tag := .nil}
  | .leaf a => {tag := .leaf, a}
  | .pair a b => {tag := .pair, a, b}

def fetch (r : Row) : Cell :=
  match r.tag with
  | .nat => .nat r.a
  | .pos => .int r.a
  | .neg => .int (-(r.a : ℤ))
  | .real => .real r.x
  | .yes => .flag true
  | .no => .flag false
  | .nil => .nil
  | .leaf => .leaf r.a
  | .pair => .pair r.a r.b

theorem decode (c : Cell) : fetch (fields c) = c := by
  cases c <;> try rfl
  · rename_i z
    by_cases h : z < 0
    · simp [fields,fetch,h,abs_of_neg h]
    · simp [fields,fetch,h,abs_of_nonneg (le_of_not_gt h)]
  · rename_i b
    cases b <;> rfl

def banks (H : Heap) (p : ℕ) := fields (H.mem p)

theorem read (H : Heap) (p : ℕ) : fetch (banks H p) = H.mem p := decode _

theorem write (H : Heap) (c : Cell) (p : ℕ) :
    banks (H.push c) p = if p = H.next then fields c else banks H p := by
  by_cases h : p = H.next <;> simp [banks,Heap.push,h]

structure Fits (M : ℕ) (H : Heap) : Prop where
  sound : Sound M H
  size : H.next ≤ M

variable {M i k : ℕ} {H J : Heap}

theorem Fits.prev (s : Fits M J) (e : Ext H J k) : Fits M H :=
  ⟨fun p hp => by rw [← e.2.2 _ hp]; exact s.sound p (hp.trans_le e.1), e.1.trans s.size⟩

theorem Fits.short (s : Fits M H) (h : i < H.next) :
    (banks H i).a ≤ M ∧ (banks H i).b ≤ M := by
  have l := s.sound i h
  have := s.size
  unfold banks
  cases e : H.mem i <;> rw [e] at l <;> simp only [Cell.legal,fields] at * <;> omega

theorem zeroDivisor (i : ℕ) :
    Arith.div.act i 0 = 0 ∧ Arith.mod.act i 0 = i := ⟨Nat.div_zero i,Nat.mod_zero i⟩

inductive Op where
  | arg | lit (v : ℕ) | nil | fst | snd | pair | tip | child (right : Bool)
  | get | empty | head | tail | nat (a : Arith) | diff | mag | neg
  | eqn | ltn | add | sub | lt

/-- Read at most two rows and write at most one. Each arithmetic result
is written directly, so checking the new row checks the result word too. -/
def act : Op → Binary
  | .arg => fun h i _ => hold h i
  | .lit n => fun h _ _ => emit h (.nat n)
  | .nil => fun h _ _ => emit h .nil
  | .fst => fun h i _ => fstP h i
  | .snd => fun h i _ => sndP h i
  | .pair => pairP
  | .tip => fun h i _ => tipP h i
  | .child b => fun h i _ => childP b h i
  | .get => getP
  | .empty => fun h i _ => isNilP h i
  | .head => headP
  | .tail => fun h i _ => tailP h i
  | .nat op => fun h i j => emit h (.nat (op.act (valN h i) (valN h j)))
  | .diff => fun h i j => emit h (.int ((valN h i : ℤ) - valN h j))
  | .mag => fun h i _ => emit h (.nat (valI h i).natAbs)
  | .neg => fun h i _ => emit h (.flag (decide (valI h i < 0)))
  | .eqn => fun h i j => emit h (.flag (decide (valN h i = valN h j)))
  | .ltn => fun h i j => emit h (.flag (decide (valN h i < valN h j)))
  | .add => fun h i j => emit h (.real (valR h i + valR h j))
  | .sub => fun h i j => emit h (.real (valR h i - valR h j))
  | .lt => fun h i j => emit h (.flag (decide (valR h i < valR h j)))

inductive Block where
  | atom (op : Op)
  | one (op : Op) (a : Block)
  | two (op : Op) (a b : Block)
  | test (c a b : Block)
  | thenDo (a b : Block)
  | keep (a b : Block)
  | walk (a : Block)
  | count (n s b : Block)

def interp : Block → Engine
  | .atom op => fun h i => act op h i i
  | .one op a => un (interp a) (fun h i => act op h i i)
  | .two op a b => bin (interp a) (interp b) (act op)
  | .test c a b => choose (interp c) (interp a) (interp b)
  | .thenDo a b => seq (interp a) (interp b)
  | .keep a b => bind (interp a) (interp b)
  | .walk a => scan (interp a)
  | .count n s b => loop (interp n) (interp s) (interp b)

def lower [Fmt X] [Fmt Y] : Gate X Y → Block
  | @Gate.arg _ _ => .atom .arg
  | @Gate.fst _ _ _ _ _ _ w => .one .fst (lower w)
  | @Gate.snd _ _ _ _ _ _ w => .one .snd (lower w)
  | @Gate.pair _ _ _ _ _ _ a b => .two .pair (lower a) (lower b)
  | @Gate.lit _ _ n => .atom (.lit n)
  | @Gate.nat _ _ op a b => .two (.nat op) (lower a) (lower b)
  | @Gate.diff _ _ a b => .two .diff (lower a) (lower b)
  | @Gate.mag _ _ w => .one .mag (lower w)
  | @Gate.neg _ _ w => .one .neg (lower w)
  | @Gate.eqn _ _ a b => .two .eqn (lower a) (lower b)
  | @Gate.ltn _ _ a b => .two .ltn (lower a) (lower b)
  | @Gate.add _ _ a b => .two .add (lower a) (lower b)
  | @Gate.sub _ _ a b => .two .sub (lower a) (lower b)
  | @Gate.lt _ _ a b => .two .lt (lower a) (lower b)
  | @Gate.branch _ _ _ _ g a b => .test (lower g) (lower a) (lower b)
  | @Gate.empty _ _ _ _ => .atom .nil
  | @Gate.tip _ _ _ _ g => .one .tip (lower g)
  | @Gate.node _ _ _ _ a b => .two .pair (lower a) (lower b)
  | @Gate.left _ _ _ _ g => .one (.child false) (lower g)
  | @Gate.right _ _ _ _ g => .one (.child true) (lower g)
  | @Gate.get _ _ _ _ a b => .two .get (lower a) (lower b)
  | @Gate.nil _ _ _ _ => .atom .nil
  | @Gate.cons _ _ _ _ a b => .two .pair (lower a) (lower b)
  | @Gate.isNil _ _ _ _ g => .one .empty (lower g)
  | @Gate.head _ _ _ _ a b => .two .head (lower a) (lower b)
  | @Gate.tail _ _ _ _ g => .one .tail (lower g)

def compile [Fmt X] [Fmt Y] : Code X Y → Block
  | @Code.gate _ _ _ _ g => lower g
  | @Code.bind _ _ _ _ _ _ a b => .keep (compile a) (compile b)
  | @Code.seq _ _ _ _ _ _ a b => .thenDo (compile a) (compile b)
  | @Code.branch _ _ _ _ c a b => .test (lower c) (compile a) (compile b)
  | @Code.scan _ _ _ _ _ _ a => .walk (compile a)
  | @Code.loop _ _ _ _ n s b => .count (lower n) (lower s) (compile b)

theorem lower_eq [Fmt X] [Fmt Y] (g : Gate X Y) : interp (lower g) = gate g := by
  induction g <;> simp only [lower,interp,gate, *] <;> rfl

theorem compile_eq [Fmt X] [Fmt Y] (c : Code X Y) :
    interp (compile c) = execute c := by
  induction c <;> simp only [compile,interp,execute,lower_eq, *]

end RealT4.Ram
