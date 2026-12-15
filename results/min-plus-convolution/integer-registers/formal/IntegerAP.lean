import RealT4.PhysicalAP

/-!
Physical integer-register implementation of the prescribed-entry program.
Adapted from *Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries*,
3sum/real-ram/v1, maintained by LamKappa, commit
c445d219781e87a60e66db52ad76e2c4ea5d7dfd, under Apache-2.0.
https://github.com/LamKappa/research-results/tree/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/formal

Changes to extracts of Heap, Physical, PhysicalFlow, PhysicalRun and Materialize:
wide cells store integers, the sole wide input is the constant one,
and a linear traversal returns singleton-bucket prescribed answers.
The injection into the original semantics is used only in proofs.
-/
namespace IntegerAP
open RealT4 RealT4.Machine

inductive ZCell where
  | nat : ℕ → ZCell
  | int : ℤ → ZCell
  | wide : ℤ → ZCell
  | flag : Bool → ZCell
  | nil : ZCell
  | leaf : ℕ → ZCell
  | pair : ℕ → ℕ → ZCell

structure ZHeap where
  next : ℕ
  mem : ℕ → ZCell

def ZHeap.empty : ZHeap := ⟨0,fun _ => .nil⟩

def ZHeap.push (H : ZHeap) (c : ZCell) : ZHeap :=
  ⟨H.next+1, fun p => if p=H.next then c else H.mem p⟩

structure Out where
  heap : ZHeap
  ptr : ℕ
  cost : ℕ

abbrev Engine := ZHeap → ℕ → Out
abbrev Unary := ZHeap → ℕ → Out
abbrev Binary := ZHeap → ℕ → ℕ → Out

def hold (H : ZHeap) (p : ℕ) : Out := ⟨H,p,1⟩
def emit (H : ZHeap) (c : ZCell) : Out := ⟨H.push c,H.next,1⟩
def pay (k : ℕ) (o : Out) : Out := ⟨o.heap,o.ptr,k+o.cost⟩

def first (H : ZHeap) (p : ℕ) := match H.mem p with | .pair i _ => i | _ => 0
def second (H : ZHeap) (p : ℕ) := match H.mem p with | .pair _ j => j | _ => 0
def valN (H : ZHeap) (p : ℕ) := match H.mem p with | .nat x => x | _ => 0
def valI (H : ZHeap) (p : ℕ) := match H.mem p with | .int x => x | _ => 0
def valW (H : ZHeap) (p : ℕ) := match H.mem p with | .wide x => x | _ => 0
def valB (H : ZHeap) (p : ℕ) := match H.mem p with | .flag x => x | _ => false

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

/-- No instructions for accessing bits of a wide register or multiplying two wide registers. -/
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
      fun H i j => emit H (.wide (valW H i + valW H j))
  | @Gate.sub _ _ a b => bin (gate a) (gate b)
      fun H i j => emit H (.wide (valW H i - valW H j))
  | @Gate.lt _ _ a b => bin (gate a) (gate b)
      fun H i j => emit H (.flag (decide (valW H i < valW H j)))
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

def seq (f g : Engine) : Engine := fun H p =>
  let a := f H p
  pay (a.cost+1) (g a.heap a.ptr)

def bind (f g : Engine) : Engine := fun H p =>
  let a := f H p
  let b := pairP a.heap p a.ptr
  pay (a.cost+1) (g b.heap b.ptr)

/-- Allocate the pair (a,(b,c)). -/
def pack3 (H : ZHeap) (a b c : ℕ) : Out :=
  let d := pairP H b c
  pay 1 (pairP d.heap a d.ptr)

/-- The input record has fields (environment, remaining-list pointer, state).
Every new call reads the next pointer from the current cell. The guard is always
true on represented nonempty lists and certifies a strictly decreasing address. -/
def restPtr (H : ZHeap) (p : ℕ) := first H (second H p)
def scan (f : Engine) (H : ZHeap) (p : ℕ) : Out :=
  let ctx := first H p
  let state := second H (second H p)
  match H.mem (restPtr H p) with
  | .pair a tl =>
    let r := pack3 H ctx a state
    let o := f r.heap r.ptr
    let w := pack3 o.heap ctx tl o.ptr
    if _h : restPtr w.heap w.ptr < restPtr H p then
      pay (o.cost+5) (scan f w.heap w.ptr)
    else hold H state
  | _ => hold H state
termination_by restPtr H p

/-- Indexed loop. Make a short integer cell for each iteration index. -/
def passes (f : Engine) (ctx : ℕ) (start : Out) : ℕ → Out
  | 0 => start
  | i+1 =>
    let r := passes f ctx start i
    let ix := emit r.heap (.nat i)
    let a := pack3 ix.heap ctx ix.ptr r.ptr
    pay (r.cost+3) (f a.heap a.ptr)

def loop (n s b : Engine) : Engine := fun H p =>
  let a := n H p
  let z := s a.heap p
  pay (a.cost+2) (passes b p z (valN a.heap a.ptr))

def execute [Fmt X] [Fmt Y] : Code X Y → Engine
  | @Code.gate _ _ _ _ g => gate g
  | @Code.bind _ _ _ _ _ _ f g => bind (execute f) (execute g)
  | @Code.seq _ _ _ _ _ _ f g => seq (execute f) (execute g)
  | @Code.branch _ _ _ _ c a b => choose (gate c) (execute a) (execute b)
  | @Code.scan _ _ _ _ _ _ f => scan (execute f)
  | @Code.loop _ _ _ _ n s b => loop (gate n) (gate s) (execute b)

inductive Input where
  | nat : ℕ → Input
  | int : ℤ → Input
  | unit : Input
  | nil : Input
  | pair : Input → Input → Input

def rows (f : α → Input) : List α → Input
  | [] => .nil
  | a::l => .pair (f a) (rows f l)

def args (u : ℕ) (X : List AP.Left) (Y : List AP.Right) (Q : List AP.Ask) : Input :=
  .pair (.pair (.nat u) (.pair (.nat 1) .unit))
    (.pair (rows (fun q => .pair (.nat q.1) (.nat q.2)) Q)
      (.pair (rows (fun y => .pair (.nat y.1) (.pair (.nat y.2.1) (.int y.2.2))) Y)
        (rows (fun x => .pair (.nat x.1) (.pair (.nat x.2.1)
          (.pair (.nat x.2.2.1) (.int x.2.2.2)))) X)))

/-- The product input has a single scale slot. No conversion from its numeric contents. -/
def load (H : ZHeap) : Input → Out
  | .nil => emit H .nil
  | .nat n => emit H (.nat n)
  | .int i => emit H (.int i)
  | .unit => emit H (.wide 1)
  | .pair a b =>
    let x := load H a
    let y := load x.heap b
    pay (x.cost+y.cost) (pairP y.heap x.ptr y.ptr)

noncomputable section

def ZCell.up : ZCell → Cell
  | .nat n => .nat n
  | .int z => .int z
  | .wide z => .real z
  | .flag b => .flag b
  | .nil => .nil
  | .leaf p => .leaf p
  | .pair p q => .pair p q

def ZHeap.up (H : ZHeap) : Heap := ⟨H.next,fun p => (H.mem p).up⟩
def Out.up (o : Out) : Phys.Out := ⟨o.heap.up,o.ptr,o.cost⟩

@[simp] theorem up_push (H : ZHeap) (c : ZCell) :
    (H.push c).up = H.up.push c.up := by
  change Heap.mk (H.next + 1) (fun p => (if p=H.next then c else H.mem p).up) =
    Heap.mk (H.next + 1) (fun p => if p=H.next then c.up else (H.mem p).up)
  congr 1
  funext p
  split <;> rfl

@[simp] theorem up_pay (k : ℕ) (o : Out) : (pay k o).up = Phys.pay k o.up := rfl
@[simp] theorem up_emit (H : ZHeap) (c : ZCell) :
    (emit H c).up = Phys.emit H.up c.up := by simp [Out.up,emit,Phys.emit]; rfl
@[simp] theorem up_hold (H : ZHeap) (p : ℕ) :
    (hold H p).up = Phys.hold H.up p := rfl

@[simp] theorem first_up (H : ZHeap) (p : ℕ) :
    Phys.first H.up p = first H p := by
  cases e : H.mem p <;> simp [Phys.first,first,ZHeap.up,e,ZCell.up]
@[simp] theorem second_up (H : ZHeap) (p : ℕ) :
    Phys.second H.up p = second H p := by
  cases e : H.mem p <;> simp [Phys.second,second,ZHeap.up,e,ZCell.up]
@[simp] theorem valN_up (H : ZHeap) (p : ℕ) :
    Phys.valN H.up p = valN H p := by
  cases e : H.mem p <;> simp [Phys.valN,valN,ZHeap.up,e,ZCell.up]
@[simp] theorem valI_up (H : ZHeap) (p : ℕ) :
    Phys.valI H.up p = valI H p := by
  cases e : H.mem p <;> simp [Phys.valI,valI,ZHeap.up,e,ZCell.up]
@[simp] theorem valB_up (H : ZHeap) (p : ℕ) :
    Phys.valB H.up p = valB H p := by
  cases e : H.mem p <;> simp [Phys.valB,valB,ZHeap.up,e,ZCell.up]
@[simp] theorem valR_up (H : ZHeap) (p : ℕ) :
    Phys.valR H.up p = (valW H p : ℝ) := by
  cases e : H.mem p <;> simp [Phys.valR,valW,ZHeap.up,e,ZCell.up]

@[simp] theorem up_h (o : Out) : o.up.heap = o.heap.up := rfl
@[simp] theorem up_p (o : Out) : o.up.ptr = o.ptr := rfl
@[simp] theorem up_t (o : Out) : o.up.cost = o.cost := rfl
@[simp] theorem up_mem (H : ZHeap) (p : ℕ) : H.up.mem p = (H.mem p).up := rfl

def Sim (f : Engine) (g : Phys.Engine) := ∀ H p, (f H p).up = g H.up p

variable {a b c : Engine} {d e f : Phys.Engine}

theorem Sim.unary (h : Sim a d) {g : Unary} {k : Phys.Unary}
    (h' : ∀ H p, (g H p).up = k H.up p) : Sim (un a g) (Phys.un d k) := by
  intro H p
  simp only [un,Phys.un,up_pay,← h H p,h']
  rfl

theorem Sim.binary (h : Sim a d) (j : Sim b e) {g : Binary} {k : Phys.Binary}
    (h' : ∀ H p q, (g H p q).up = k H.up p q) : Sim (bin a b g) (Phys.bin d e k) := by
  intro H p
  simp only [bin,Phys.bin,up_pay,← h H p,h',up_h,up_p,up_t,← j (a H p).heap p]

theorem Sim.select (h : Sim a d) (j : Sim b e) (k : Sim c f) :
    Sim (choose a b c) (Phys.choose d e f) := by
  intro H p
  simp only [choose,Phys.choose,up_pay,← h H p]
  simp only [up_h,up_p,up_t,valB_up,apply_ite Out.up,j _ _,k _ _]

theorem gate_sim [Fmt X] [Fmt Y] (g : Gate X Y) : Sim (gate g) (Phys.gate g) := by
  induction g with
  | arg => exact up_hold
  | lit => intro H _; simp [gate,Phys.gate,ZCell.up]
  | nil | empty => intro H _; simp [gate,Phys.gate,ZCell.up]
  | branch _ _ _ i j k => exact i.select j k
  | fst _ i | snd _ i | mag _ i | neg _ i | tip _ i =>
    apply i.unary
    intro H p
    simp [fstP,sndP,tipP,Phys.fstP,Phys.sndP,Phys.tipP,ZCell.up]
  | pair _ _ i j | nat _ _ _ i j | diff _ _ i j | eqn _ _ i j | ltn _ _ i j
  | add _ _ i j | sub _ _ i j | lt _ _ i j | node _ _ i j | cons _ _ i j =>
    apply i.binary j
    intro H p q
    simp [pairP,Phys.pairP,ZCell.up]
  | left _ i | right _ i | isNil _ i | tail _ i =>
    apply i.unary
    intro H p
    cases hp : H.mem p <;>
      simp [childP,Phys.childP,isNilP,Phys.isNilP,tailP,Phys.tailP,ZHeap.up,hp,ZCell.up]
  | get _ _ i j | head _ _ i j =>
    apply i.binary j
    intro H p q
    cases hp : H.mem p <;> simp [getP,headP,Phys.getP,Phys.headP,ZHeap.up,hp,ZCell.up]

@[simp] theorem pair_up (H : ZHeap) (p q : ℕ) :
    (pairP H p q).up = Phys.pairP H.up p q := by simp [pairP,Phys.pairP,ZCell.up]

@[simp] theorem pack3_up (H : ZHeap) (p q r : ℕ) :
    (pack3 H p q r).up = Phys.pack3 H.up p q r := by
  simp only [pack3,Phys.pack3,up_pay,← pair_up H q r,up_h,up_p,pair_up (pairP H q r).heap]

@[simp] theorem rest_up (H : ZHeap) (p : ℕ) :
    Phys.restPtr H.up p = restPtr H p := by simp [Phys.restPtr,restPtr]

theorem nat_up (H : ZHeap) (n : ℕ) :
    (emit H (.nat n)).up = Phys.emit H.up (.nat n) := up_emit _ (.nat n)

theorem Sim.passes' (h : Sim a d) (ctx : ℕ) (z : Out) (n : ℕ) :
    (passes a ctx z n).up = Phys.passes d ctx z.up n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [passes,Phys.passes,← ih]
    simp only [up_h,up_p,up_t,up_pay,← nat_up,← pack3_up,← h _ _]

theorem scan_sim (h : Sim a d) (H : ZHeap) (p : ℕ) :
    (scan a H p).up = Phys.scan d H.up p := by
  rw [scan,Phys.scan]
  simp only [first_up,second_up,rest_up,up_mem]
  cases he : H.mem (restPtr H p) with
  | pair i tl =>
    let ctx := first H p
    let state := second H (second H p)
    let r := pack3 H ctx i state
    let o := a r.heap r.ptr
    let w := pack3 o.heap ctx tl o.ptr
    simp only [ZCell.up,← pack3_up,up_h,up_p,up_t,← h _ _,rest_up]
    change (if _ : restPtr w.heap w.ptr < restPtr H p then
        pay (o.cost+5) (scan a w.heap w.ptr) else hold H state).up =
      (if _ : restPtr w.heap w.ptr < restPtr H p then
        Phys.pay (o.cost+5) (Phys.scan d w.heap.up w.ptr) else Phys.hold H.up state)
    by_cases lt : restPtr w.heap w.ptr < restPtr H p
    · rw [dite_eq_left lt,dite_eq_left lt,up_pay,scan_sim h w.heap w.ptr]
    · rw [dite_eq_right lt,dite_eq_right lt,up_hold]
  | _ => rfl
termination_by restPtr H p

theorem execute_sim [Fmt X] [Fmt Y] (p : Code X Y) :
    Sim (execute p) (Phys.execute p) := by
  induction p with
  | gate g => exact gate_sim g
  | @bind X Y Z _ _ _ f g i j =>
    intro H p
    simp only [execute,Phys.execute,bind,Phys.bind,up_pay,← i H p,
      up_h,up_t,up_p,← pair_up,← j _ _]
  | @seq X Y Z _ _ _ f g i j =>
    intro H p
    simp only [execute,Phys.execute,seq,Phys.seq,up_pay,← i H p,
      up_h,up_t,up_p,← j _ _]
  | branch g _ _ i j => exact (gate_sim g).select i j
  | scan _ i => exact scan_sim i
  | loop n s _ j =>
    intro H p
    simp only [execute,Phys.execute,loop,Phys.loop,up_pay,← gate_sim n H p,
      up_h,up_p,up_t,← gate_sim s _ p,valN_up,← j.passes']

def Input.up : Input → Data
  | .nil => .nil
  | .nat n => .nat n
  | .int i => .int i
  | .unit => .real 1
  | .pair a b => .pair a.up b.up

theorem load_up (H : ZHeap) (x : Input) :
    (load H x).up = Phys.load H.up x.up := by
  induction x generalizing H with
  | pair a b i j =>
    simp only [load,Input.up,Phys.load,up_pay,← i H,up_h,up_p,up_t,← j _,pair_up]
  | _ => simp [load,Input.up,Phys.load,ZCell.up]

theorem rows_up [Fmt α] (l : List α) (g : α → Input)
    (h : ∀ a, (g a).up = pack a) : (rows g l).up = pack l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Data.pair (g a).up (rows g l).up = Data.pair (pack a) (pack l)
    rw [h,ih]

variable {u : ℕ} {X : List AP.Left} {Y : List AP.Right} {Q : List AP.Ask}

theorem args_up (u : ℕ) (X : List AP.Left) (Y : List AP.Right) (Q : List AP.Ask) :
    (args u X Y Q).up = pack ((u,(1:ℕ),(1:ℝ)),Q,Y,X) := by
  simp only [args,Input.up]
  rw [rows_up Q _ (by intro; rfl),rows_up Y _ (by intro; rfl),rows_up X _ (by intro; rfl)]
  rfl

/-- The syntax tree is fixed. The product values occur only in the specification. -/
def start (u : ℕ) (X : List AP.Left) (Y : List AP.Right) (Q : List AP.Ask) : Out :=
  let init := load ZHeap.empty (args u X Y Q)
  pay init.cost (execute AP.multiply init.heap init.ptr)

theorem start_up (u : ℕ) (X : List AP.Left) (Y : List AP.Right) (Q : List AP.Ask) :
    (start u X Y Q).up = Phys.start AP.multiply ((u,(1:ℕ),(1:ℝ)),Q,Y,X) := by
  have emp : ZHeap.empty.up = Heap.empty := rfl
  simp only [start, Phys.start, up_pay, ← emp, ← args_up u X Y Q, ← load_up, up_h,
    up_p, up_t, execute_sim AP.multiply _ _]

private theorem transport {u n : ℕ} {o : Out} {r : Phys.Out} {x y : List (List ℤ)}
    (e : o.up = r) (f : x = y)
    (hr : At r.heap r.ptr (pack y) ∧ Sound (AP.cap u) r.heap ∧ r.cost ≤ n ∧
      r.heap.next ≤ n ∧ n < 2^AP.wordBits u ∧ AP.cap u < 2^AP.wordBits u) :
    At o.heap.up o.ptr (pack x) ∧ Sound (AP.cap u) o.heap.up ∧ o.cost ≤ n ∧
      o.heap.next ≤ n ∧ n < 2^AP.wordBits u ∧ AP.cap u < 2^AP.wordBits u := by
  subst r
  subst y
  exact hr

/-- Bounds on all short words and on the pointer allocation counter. -/
theorem certified (s : AP.RawOK u 1 X Y Q) :
    let o := start u X Y Q
    let B := AP.footprint u X.length Y.length Q.length 1
    At o.heap.up o.ptr (pack (AP.outputs 1 X Y Q)) ∧ Sound (AP.cap u) o.heap.up ∧
      o.cost ≤ B ∧ o.heap.next ≤ B ∧ B < 2^AP.wordBits u ∧ AP.cap u < 2^AP.wordBits u := by
  exact transport (u:=u) (n:=AP.footprint u X.length Y.length Q.length 1)
    (start_up u X Y Q) s.outputs (AP.physical s (show (0:ℝ) < 1 from zero_lt_one))

end

structure Printed where
  data : List ℤ
  cost : ℕ

/-- Each record charges four fixed-size pointer operations (including the output
write). A constant final tick inspects the list terminator. -/
def read (H : ZHeap) (p : ℕ) : Printed :=
  match H.mem p with
  | .pair a q =>
    if _h : q < p then
      let r := read H q
      ⟨valI H (first H a) :: r.data, 4+r.cost⟩
    else ⟨[],1⟩
  | _ => ⟨[],1⟩
termination_by p

variable {u : ℕ} {X : List AP.Left} {Y : List AP.Right} {Q : List AP.Ask}

theorem read_ok {H : ZHeap} {p : ℕ} (s : Sound (AP.cap u) H.up)
    (h : At H.up p (pack (AP.outputs 1 X Y Q))) :
    (read H p).data = Q.map (fun t => AP.rawAnswer X Y t 0) ∧
    (read H p).cost = 4*Q.length+1 := by
  induction Q generalizing p with
  | nil =>
    change At H.up p .nil at h
    cases h with
    | nil _ e =>
      rw [up_mem] at e
      cases hp : H.mem p <;> simp [hp,ZCell.up] at e
      rw [read]
      simp [hp]
  | cons t q ih =>
    change At H.up p (.pair (.pair (.int (AP.rawAnswer X Y t 0)) .nil)
      (pack (AP.outputs 1 X Y q))) at h
    cases h with
    | pair hp e ha hq =>
      rename_i i j
      have bound := s p hp
      rw [e] at bound
      have lt : j < p := bound.2
      have hv := Phys.val_int (Phys.first_at ha)
      rw [first_up,valI_up] at hv
      have eq : H.mem p = .pair i j := by
        rw [up_mem] at e
        cases hcell : H.mem p <;> simp [hcell,ZCell.up] at e ⊢
        exact e
      obtain ⟨hd,hc⟩ := ih hq
      rw [read]
      simp only [eq,dite_eq_left lt,hv,hd,hc,List.map_cons,List.length_cons,true_and]
      omega

noncomputable section

/-- The output and counter are two projections of a single execution. -/
def run (u : ℕ) (X : List AP.Left) (Y : List AP.Right) (Q : List AP.Ask) : Printed :=
  let o := start u X Y Q
  let r := read o.heap o.ptr
  ⟨r.data,o.cost+r.cost⟩

def solve (u : ℕ) (X : List AP.Left) (Y : List AP.Right) (Q : List AP.Ask) : List ℤ :=
  (run u X Y Q).data

def ticks (u : ℕ) (X : List AP.Left) (Y : List AP.Right) (Q : List AP.Ask) : ℕ :=
  (run u X Y Q).cost

theorem solve_eq (s : AP.RawOK u 1 X Y Q) :
    solve u X Y Q = Q.map (fun t => AP.rawAnswer X Y t 0) :=
  (read_ok (certified s).2.1 (certified s).1).1

theorem ticks_le (s : AP.RawOK u 1 X Y Q) :
    ticks u X Y Q ≤ AP.footprint u X.length Y.length Q.length 1 + 4*Q.length + 1 := by
  have hs := certified s
  have hc := (read_ok hs.2.1 hs.1).2
  unfold ticks run
  dsimp only
  rw [hc,← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_right hs.2.2.1 _) _

end
end IntegerAP
