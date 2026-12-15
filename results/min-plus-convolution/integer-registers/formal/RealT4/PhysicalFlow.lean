import RealT4.PhysicalGate

noncomputable section
namespace RealT4.Machine.Phys

def seq (f g : Engine) : Engine := fun H p =>
  let a := f H p
  pay (a.cost+1) (g a.heap a.ptr)

def bind (f g : Engine) : Engine := fun H p =>
  let a := f H p
  let b := pairP a.heap p a.ptr
  pay (a.cost+1) (g b.heap b.ptr)

/-- Allocate the pair (a,(b,c)). -/
def pack3 (H : Heap) (a b c : ℕ) : Out :=
  let d := pairP H b c
  pay 1 (pairP d.heap a d.ptr)

/-- The input record has fields (environment, remaining-list pointer, state).
Every new call reads the next pointer from the current cell. The guard is always
true on represented nonempty lists and certifies a strictly decreasing address. -/
def restPtr (H : Heap) (p : ℕ) := first H (second H p)
def scan (f : Engine) (H : Heap) (p : ℕ) : Out :=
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

variable {M n m t p q r : ℕ} {H : Heap} {a b c d x y z : Data} {u v : Engine}

theorem On.seq (hu : On M u a b n) (hv : On M v b c m) (h : n+m+1 ≤ t) :
    On M (seq u v) a c t := by
  intro H p s x
  have ha := hu H p s x
  have hb := hv _ _ ha.sound ha.resultAt
  exact hb.prior (ha.grow.relax (Nat.le_succ _)) (Nat.add_le_add_right ha.ticks 1) (by omega)

theorem On.bind (hu : On M u a b n) (hv : On M v (.pair a b) c m) (h : n+m+1 ≤ t) :
    On M (bind u v) a c t := by
  intro H p s x
  have ha := hu H p s x
  have hi := pair_ok ha.sound (x.ext ha.grow) ha.resultAt
  have hb := hv _ _ hi.sound hi.resultAt
  exact hb.prior (ha.grow.join hi.grow le_rfl) (Nat.add_le_add_right ha.ticks 1) (by omega)

theorem pack3_ok (s : Sound M H) (x : At H p a) (y : At H q b) (z : At H r c) :
    Done M H (pack3 H p q r) (.pair a (.pair b c)) 2 := by
  have hb := pair_ok s y z
  have hc := pair_ok hb.sound (x.ext hb.grow) hb.resultAt
  exact hc.prior hb.grow le_rfl le_rfl

theorem rest3 (H : Heap) (p q r : ℕ) :
    restPtr (pack3 H p q r).heap (pack3 H p q r).ptr = q := by
  simp [restPtr,pack3,first,second,pairP,pay,emit,Heap.push]

theorem On.scanNil (f : Engine) (ht : 1 ≤ t) :
    On M (scan f) (.pair a (.pair .nil c)) c t := by
  intro H p s w
  have hz := second_at (second_at w)
  have hd : At H (restPtr H p) .nil := first_at (second_at w)
  have he : H.mem (restPtr H p) = .nil := by cases hd;assumption
  rw [scan]
  simp only [he]
  exact (retained s hz).relax ht

theorem On.scanCons (f : Engine)
    (hp : On M f (.pair x (.pair a y)) z n)
    (hq : On M (scan f) (.pair x (.pair b z)) d m) (ht : n+m+5 ≤ t) :
    On M (scan f) (.pair x (.pair (.pair a b) y)) d t := by
  intro H p s w
  have hx := first_at w
  have hs := second_at (second_at w)
  have hcell : At H (restPtr H p) (.pair a b) := first_at (second_at w)
  cases hcell with
  | pair h e ha hb =>
    rename_i i j
    have small := s _ h
    rw [e] at small
    have lt : j < restPtr H p := small.2
    have hl := pack3_ok s hx ha hs
    have hr := hp _ _ hl.sound hl.resultAt
    have h₁ := hl.grow.join hr.grow le_rfl
    have hl' := pack3_ok hr.sound (hx.ext h₁) (hb.ext h₁) hr.resultAt
    have hh := hq _ _ hl'.sound hl'.resultAt
    have all := h₁.join hl'.grow (show 2+n+2 ≤ n+5 by omega)
    rw [scan]
    simp only [e,rest3,lt,dite_true]
    exact hh.prior all (Nat.add_le_add_right hr.ticks 5) (by omega)

end RealT4.Machine.Phys
