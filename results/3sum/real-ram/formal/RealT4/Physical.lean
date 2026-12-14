import RealT4.Heap

/-!
A deterministic, pointer-level interpreter. Registers store an address, a scalar or
one real input. The store is append-only. The extra counter "cost" is a ghost
counter and is never consulted for execution. Each tick covers a bounded number
of primitive RAM operations. Record fields can occupy separate banks.
-/
noncomputable section
namespace RealT4.Machine.Phys

structure Out where
  heap : Heap
  ptr : ℕ
  cost : ℕ

abbrev Engine := Heap → ℕ → Out
abbrev Unary := Heap → ℕ → Out
abbrev Binary := Heap → ℕ → ℕ → Out

def hold (H : Heap) (p : ℕ) : Out := ⟨H,p,1⟩
def emit (H : Heap) (c : Cell) : Out := ⟨H.push c,H.next,1⟩
def pay (k : ℕ) (o : Out) : Out := ⟨o.heap,o.ptr,k+o.cost⟩

def first (H : Heap) (p : ℕ) := match H.mem p with | .pair i _ => i | _ => 0
def second (H : Heap) (p : ℕ) := match H.mem p with | .pair _ j => j | _ => 0
def valN (H : Heap) (p : ℕ) := match H.mem p with | .nat x => x | _ => 0
def valI (H : Heap) (p : ℕ) := match H.mem p with | .int x => x | _ => 0
def valR (H : Heap) (p : ℕ) := match H.mem p with | .real x => x | _ => 0
def valB (H : Heap) (p : ℕ) := match H.mem p with | .flag x => x | _ => false

def un (g : Engine) (op : Unary) : Engine := fun H p =>
  let w := g H p
  pay w.cost (op w.heap w.ptr)
def bin (g h : Engine) (op : Binary) : Engine := fun H p =>
  let a := g H p
  let b := h a.heap p
  pay (a.cost+b.cost) (op b.heap a.ptr b.ptr)
def choose (g yes no : Engine) : Engine := fun H p =>
  let w := g H p
  pay (w.cost+1) (if valB w.heap w.ptr then yes w.heap p else no w.heap p)

def fstP : Unary := fun H p => hold H (first H p)
def sndP : Unary := fun H p => hold H (second H p)
def pairP : Binary := fun H p q => emit H (.pair p q)
def tipP : Unary := fun H p => emit H (.leaf p)
def childP (right : Bool) : Unary := fun H p =>
  match H.mem p with
  | .pair i j => hold H (if right then j else i)
  | _ => emit H .nil
def getP : Binary := fun H p q =>
  match H.mem p with
  | .leaf i => hold H i
  | _ => hold H q
def isNilP : Unary := fun H p =>
  match H.mem p with
  | .nil => emit H (.flag true)
  | _ => emit H (.flag false)
def headP : Binary := fun H p q =>
  match H.mem p with
  | .pair i _ => hold H i
  | _ => hold H q
def tailP : Unary := fun H p =>
  match H.mem p with
  | .pair _ j => hold H j
  | _ => hold H p

/-- No instructions for accessing bits of a real or multiplying two reals. -/
def gate [Fmt X] [Fmt Y] : Gate X Y → Engine
  | @Gate.arg _ _ => hold
  | @Gate.fst _ _ _ _ _ _ w => un (gate w) fstP
  | @Gate.snd _ _ _ _ _ _ w => un (gate w) sndP
  | @Gate.pair _ _ _ _ _ _ a b => bin (gate a) (gate b) pairP
  | @Gate.lit _ _ n => fun H _ => emit H (.nat n)
  | @Gate.nat _ _ op a b => bin (gate a) (gate b)
      fun H i j => emit H (.nat (op.act (valN H i) (valN H j)))
  | @Gate.diff _ _ a b => bin (gate a) (gate b)
      fun H i j => emit H (.int ((valN H i:ℤ) - valN H j))
  | @Gate.mag _ _ w => un (gate w) fun H i => emit H (.nat (valI H i).natAbs)
  | @Gate.neg _ _ w => un (gate w) fun H i => emit H (.flag (decide (valI H i < 0)))
  | @Gate.eqn _ _ a b => bin (gate a) (gate b)
      fun H i j => emit H (.flag (decide (valN H i = valN H j)))
  | @Gate.ltn _ _ a b => bin (gate a) (gate b)
      fun H i j => emit H (.flag (decide (valN H i < valN H j)))
  | @Gate.add _ _ a b => bin (gate a) (gate b)
      fun H i j => emit H (.real (valR H i + valR H j))
  | @Gate.sub _ _ a b => bin (gate a) (gate b)
      fun H i j => emit H (.real (valR H i - valR H j))
  | @Gate.lt _ _ a b => bin (gate a) (gate b)
      fun H i j => emit H (.flag (decide (valR H i < valR H j)))
  | @Gate.branch _ _ _ _ g a b => choose (gate g) (gate a) (gate b)
  | @Gate.empty _ _ _ _ => fun H _ => emit H .nil
  | @Gate.tip _ _ _ _ g => un (gate g) tipP
  | @Gate.node _ _ _ _ a b => bin (gate a) (gate b) pairP
  | @Gate.left _ _ _ _ g => un (gate g) (childP false)
  | @Gate.right _ _ _ _ g => un (gate g) (childP true)
  | @Gate.get _ _ _ _ a b => bin (gate a) (gate b) getP
  | @Gate.nil _ _ _ _ => fun H _ => emit H .nil
  | @Gate.cons _ _ _ _ a b => bin (gate a) (gate b) pairP
  | @Gate.isNil _ _ _ _ g => un (gate g) isNilP
  | @Gate.head _ _ _ _ a b => bin (gate a) (gate b) headP
  | @Gate.tail _ _ _ _ g => un (gate g) tailP

structure Done (M : ℕ) (H : Heap) (o : Out) (result : Data) (k : ℕ) : Prop where
  grow : Ext H o.heap k
  sound : Sound M o.heap
  resultAt : At o.heap o.ptr result
  ticks : o.cost ≤ k

def On (M : ℕ) (e : Engine) (x y : Data) (t : ℕ) :=
  ∀ H p, Sound M H → At H p x → Done M H (e H p) y t

variable {M j n p k : ℕ} {x y a b : Data} {H J : Heap} {o : Out}

theorem Done.relax (d : Done M H o y j) (h : j ≤ n) : Done M H o y n :=
  ⟨d.grow.relax h,d.sound,d.resultAt,d.ticks.trans h⟩

theorem Done.prior (d : Done M J o y j) (h : Ext H J k) {m : ℕ}
    (hm : m ≤ k) (hk : k+j ≤ n) : Done M H (pay m o) y n :=
  ⟨h.join d.grow hk,d.sound,d.resultAt,(Nat.add_le_add hm d.ticks).trans hk⟩

theorem retained (s : Sound M H) (t : At H p x) : Done M H (hold H p) x 1 :=
  ⟨.same H 1,s,t,le_rfl⟩

theorem val_nat {w : ℕ} (a : At H p (.nat w)) : valN H p = w := by
  cases a with | nat _ _ he => simp [valN,he]
theorem val_int {w : ℤ} (a : At H p (.int w)) : valI H p = w := by
  cases a with | int _ _ he => simp [valI,he]
theorem val_real {w : ℝ} (a : At H p (.real w)) : valR H p = w := by
  cases a with | real _ _ he => simp [valR,he]
theorem val_bool {w : Bool} (a : At H p (.flag w)) : valB H p = w := by
  cases a with | flag _ _ he => simp [valB,he]
theorem first_at (a : At H p (.pair x y)) : At H (first H p) x := by
  cases a with | pair _ he l r => simpa [first,he]
theorem second_at (a : At H p (.pair x y)) : At H (second H p) y := by
  cases a with | pair _ he l r => simpa [second,he]

theorem out_nat {w : ℕ} (s : Sound M H) (h : w ≤ M) :
    Done M H (emit H (.nat w)) (.nat w) 1 :=
  ⟨.push _ _,s.push h,.nat w (Nat.lt_succ_self _) (by simp [emit,Heap.push]),le_rfl⟩
theorem out_int {w : ℤ} (s : Sound M H) (h : w.natAbs ≤ M) :
    Done M H (emit H (.int w)) (.int w) 1 :=
  ⟨.push _ _,s.push h,.int w (Nat.lt_succ_self _) (by simp [emit,Heap.push]),le_rfl⟩
theorem out_real (s : Sound M H) (x : ℝ) :
    Done M H (emit H (.real x)) (.real x) 1 :=
  ⟨.push _ _,s.push trivial,.real x (Nat.lt_succ_self _) (by simp [emit,Heap.push]),le_rfl⟩
theorem out_bool (s : Sound M H) (x : Bool) :
    Done M H (emit H (.flag x)) (.flag x) 1 :=
  ⟨.push _ _,s.push trivial,.flag x (Nat.lt_succ_self _) (by simp [emit,Heap.push]),le_rfl⟩
theorem out_nil (s : Sound M H) : Done M H (emit H .nil) .nil 1 :=
  ⟨.push _ _,s.push trivial,.nil (Nat.lt_succ_self _) (by simp [emit,Heap.push]),le_rfl⟩

theorem pair_ok (s : Sound M H) (ha : At H p a) (hb : At H j b) :
    Done M H (pairP H p j) (.pair a b) 1 := by
  have e := Ext.push H (.pair p j)
  exact ⟨e,s.push (show p < H.next ∧ j < H.next from ⟨ha.lt,hb.lt⟩),
    .pair (Nat.lt_succ_self _) (by simp [pairP,emit,Heap.push]) (ha.ext e) (hb.ext e),le_rfl⟩

theorem tip_ok (s : Sound M H) (ha : At H p a) :
    Done M H (tipP H p) (.leaf a) 1 := by
  have e := Ext.push H (.leaf p)
  exact ⟨e,s.push ha.lt,
    .leaf (Nat.lt_succ_self _) (by simp [tipP,emit,Heap.push]) (ha.ext e),le_rfl⟩

end RealT4.Machine.Phys
