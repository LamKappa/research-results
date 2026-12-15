import MinPlus.Machine

/-!
Ordinary binary work for `Machine.Arith`. The data path operates directly
on the low-digit-first tapes of `Wire`; the natural numbers in the
specifications are denotations. These tapes are never auxiliary registers.

One column gets 32 bit steps, including the two reads, end markers,
the Boolean cell, carry or borrow, output, control and tape motion.
`max x.length y.length` in a row is the clock of a simultaneous scan
ending when *both* tapes have ended; it can also be marked in unary on a
preliminary scan charged within these 32 steps. The other recursions
read to the end and then visit the digits in reverse. Work counts are
annotations, not input to any decision. No operation addresses memory
by the value of a tape.
-/
namespace MinPlus.PrimeWord
open RealT4 RealT4.Machine
open Wire (value)

abbrev Tape := List Bool

/-- false selects addition and true selects subtraction.
The first output is the outgoing carry or borrow. -/
def cell (sub x y c : Bool) : Bool × Bool :=
  ((((if sub then !x else x) && (y || c)) || (y && c)), xor x (xor y c))

theorem cell_add (x y c : Bool) :
    2*(cell false x y c).1.toNat + (cell false x y c).2.toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

theorem cell_sub (x y c : Bool) :
    (cell true x y c).2.toNat + y.toNat + c.toNat =
      x.toNat + 2*(cell true x y c).1.toNat := by
  cases x <;> cases y <;> cases c <;> decide

def columns (sub : Bool) : ℕ → Tape → Tape → Bool → Run (Bool × Tape)
  | 0,_,_,c => ⟨(c, if sub then [] else [c]),32⟩
  | w+1,x,y,c =>
    let v := cell sub (x.headD false) (y.headD false) c
    let r := columns sub w x.tail y.tail v.1
    ⟨(r.val.1,v.2 :: r.val.2),r.cost + 32⟩

theorem columns_cost (sub : Bool) (w : ℕ) (x y : Tape) (c : Bool) :
    (columns sub w x y c).cost = 32*(w+1) := by
  induction w generalizing x y c with
  | zero => rfl
  | succ w ih => simp only [columns,ih]; omega

theorem columns_len (sub : Bool) (w : ℕ) (x y : Tape) (c : Bool) :
    (columns sub w x y c).val.2.length = w + (if sub then 0 else 1) := by
  induction w generalizing x y c with
  | zero => cases sub <;> rfl
  | succ w ih => simp only [columns,List.length_cons,ih]; omega

theorem peel (x : Tape) : value x = 2*value x.tail + (x.headD false).toNat := by
  cases x <;> rfl

theorem columns_add {w : ℕ} {x y : Tape} (hx : x.length ≤ w) (hy : y.length ≤ w) (c : Bool) :
    value (columns false w x y c).val.2 = value x + value y + c.toNat := by
  induction w generalizing x y c with
  | zero =>
    have h₁ : x = [] := List.length_eq_zero_iff.mp (by omega)
    have h₂ : y = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h₁,h₂,columns,value]
  | succ w ih =>
    have h := cell_add (x.headD false) (y.headD false) c
    have tx : x.tail.length ≤ w := by rw [List.length_tail]; omega
    have ty : y.tail.length ≤ w := by rw [List.length_tail]; omega
    simp only [columns,value,ih tx ty]
    have := peel x
    have := peel y
    omega

theorem columns_sub {w : ℕ} {x y : Tape} (hx : x.length ≤ w) (hy : y.length ≤ w) (c : Bool) :
    let u := (columns true w x y c).val
    value u.2 + value y + c.toNat = value x + 2^w*u.1.toNat := by
  induction w generalizing x y c with
  | zero =>
    have h₁ : x = [] := List.length_eq_zero_iff.mp (by omega)
    have h₂ : y = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h₁,h₂,columns,value]
  | succ w ih =>
    have h := cell_sub (x.headD false) (y.headD false) c
    have tx : x.tail.length ≤ w := by rw [List.length_tail]; omega
    have ty : y.tail.length ≤ w := by rw [List.length_tail]; omega
    have t := ih tx ty (cell true (x.headD false) (y.headD false) c).1
    simp only [columns,value,pow_succ',Nat.mul_assoc] at t ⊢
    have := peel x
    have := peel y
    omega

def add (x y : Tape) : Run Tape :=
  let u := columns false (max x.length y.length) x y false
  ⟨u.val.2,u.cost⟩

theorem add_ok (x y : Tape) : value (add x y).val = value x + value y := by
  simpa [add] using columns_add (le_max_left x.length y.length)
    (le_max_right x.length y.length) false

theorem add_len (x y : Tape) : (add x y).val.length = max x.length y.length + 1 :=
  columns_len false _ _ _ _

theorem add_cost (x y : Tape) : (add x y).cost = 32*(max x.length y.length + 1) :=
  columns_cost false _ _ _ _

def diff (x y : Tape) : Run (Bool × Tape) :=
  columns true (max x.length y.length) x y false

theorem diff_len (x y : Tape) : (diff x y).val.2.length = max x.length y.length :=
  columns_len true _ _ _ _

theorem diff_cost (x y : Tape) : (diff x y).cost = 32*(max x.length y.length + 1) :=
  columns_cost true _ _ _ _

theorem diff_ok (x y : Tape) :
    ((diff x y).val.1 = true ↔ value x < value y) ∧
    ((diff x y).val.1 = false → value (diff x y).val.2 + value y = value x) := by
  let w := max x.length y.length
  have hv : value (diff x y).val.2 + value y = value x + 2^w*(diff x y).val.1.toNat :=
    columns_sub (le_max_left x.length y.length) (le_max_right x.length y.length) false
  have hx : value x < 2^w :=
    (Wire.fits x).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hz := Wire.fits (diff x y).val.2
  rw [diff_len] at hz
  change _ < 2^w at hz
  cases he : (diff x y).val.1 <;> simp [he] at hv ⊢ <;> omega

def sub (x y : Tape) : Run Tape :=
  let u := diff x y
  ⟨if u.val.1 then [] else u.val.2, u.cost + 8⟩

theorem sub_ok (x y : Tape) : value (sub x y).val = value x - value y := by
  obtain ⟨h₁,h₂⟩ := diff_ok x y
  cases he : (diff x y).val.1 <;> simp [sub,he,value] at h₁ h₂ ⊢ <;> omega

/-- Horner's rule on the first tape. A leading shift in value is a
single low-end cons on a binary tape. -/
def times (y : Tape) : Tape → Run Tape
  | [] => ⟨[],32⟩
  | b::x =>
    let u := times y x
    let v := add (false::u.val) (if b then y else [])
    ⟨v.val,u.cost + v.cost + 32⟩

theorem times_ok (x y : Tape) : value (times y x).val = value x * value y := by
  induction x with
  | nil => simp [times,value]
  | cons b x ih =>
    cases b <;> simp [times,add_ok,value,ih] <;> ring

theorem times_len (x y : Tape) :
    (times y x).val.length ≤ y.length + 2*x.length := by
  induction x with
  | nil => simp [times]
  | cons b x ih =>
    cases b <;> simp only [times,add_len,List.length_cons,ite_true,Bool.false_eq_true,
      ite_false,List.length_nil] <;> omega

theorem times_cost {w : ℕ} {x y : Tape} (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (times y x).cost ≤ 32 + x.length*(128*(w+1)) := by
  induction x with
  | nil => simp [times]
  | cons b x ih =>
    simp only [List.length_cons] at hx
    have h := ih (by omega)
    have hu := times_len x y
    have hb : (if b then y else []).length ≤ w := by cases b <;> simp [hy]
    simp only [times,add_cost,List.length_cons]
    rw [Nat.succ_mul x.length]
    omega

/-- Nonzero test by a complete scan, including all padding. -/
def nonzero : Tape → Run Bool
  | [] => ⟨false,8⟩
  | b::x =>
    let u := nonzero x
    ⟨b || u.val,u.cost+8⟩

theorem nonzero_ok (x : Tape) : (nonzero x).val = true ↔ 0 < value x := by
  induction x with
  | nil => simp [nonzero,value]
  | cons b x ih => cases b <;> simp [nonzero,value,ih]

theorem nonzero_cost (x : Tape) : (nonzero x).cost = 8*(x.length+1) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [nonzero,ih,List.length_cons]; omega

/-- Long division of a prefix. The next bit either retains the trial
remainder (borrow) or replaces it by the difference (no borrow). -/
def long (y : Tape) : Tape → Run (Tape × Tape)
  | [] => ⟨([],[]),32⟩
  | b::x =>
    let u := long y x
    let z := b::u.val.2
    let d := diff z y
    ⟨((!d.val.1)::u.val.1, if d.val.1 then z else d.val.2),u.cost+d.cost+32⟩

theorem long_ok {y : Tape} (hy : 0 < value y) (x : Tape) :
    let u := (long y x).val
    value y * value u.1 + value u.2 = value x ∧ value u.2 < value y := by
  induction x with
  | nil => exact ⟨by simp [long,value],hy⟩
  | cons b x ih =>
    let u := (long y x).val
    let z := b::u.2
    let d := (diff z y).val
    obtain ⟨h₁,h₂⟩ := diff_ok z y
    have hz : value z = 2*value u.2 + b.toNat := rfl
    have hu : value y * value u.1 + value u.2 = value x := ih.1
    have hr : value u.2 < value y := ih.2
    have hb := b.toNat_le
    change (d.1 = true ↔ _) at h₁
    change d.1 = false → value d.2 + value y = value z at h₂
    change value y * value ((!d.1)::u.1) + value (if d.1 then z else d.2) = value (b::x) ∧
      value (if d.1 then z else d.2) < value y
    cases he : d.1
    · have hd := h₂ he
      simp only [Bool.not_false,Bool.false_eq_true,ite_false,value,Bool.toNat_true]
      constructor
      · rw [← hu]
        nlinarith only [hd,hz]
      · omega
    · have hd := h₁.mp he
      simp only [Bool.not_true,ite_true,value,Bool.toNat_false]
      constructor
      · rw [← hu,hz]; ring
      · exact hd

theorem long_len (x y : Tape) :
    (long y x).val.1.length = x.length ∧ (long y x).val.2.length ≤ y.length+x.length := by
  induction x with
  | nil => simp [long]
  | cons b x ih =>
    simp only [long,List.length_cons,ih.1,true_and]
    split <;> simp only [diff_len,List.length_cons] <;> omega

theorem long_cost {w : ℕ} {x y : Tape} (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (long y x).cost ≤ 32 + x.length*(128*(w+1)) := by
  induction x with
  | nil => simp [long]
  | cons b x ih =>
    simp only [List.length_cons] at hx
    have h := ih (by omega)
    have hu := (long_len x y).2
    simp only [long,diff_cost,List.length_cons]
    rw [Nat.succ_mul x.length]
    omega

/-- A zero divisor gives quotient zero and returns the entire dividend,
as in natural number division and remainder in the source program. -/
def divide (x y : Tape) : Run (Tape × Tape) :=
  let t := nonzero y
  if t.val then
    let r := long y x
    ⟨r.val,t.cost+r.cost+8⟩
  else
    ⟨([],x),t.cost + 8*(x.length+1)⟩

theorem divide_ok (x y : Tape) :
    let z := (divide x y).val
    value z.1 = value x / value y ∧ value z.2 = value x % value y := by
  unfold divide
  dsimp only
  split
  next ht =>
    have hy := (nonzero_ok y).mp ht
    obtain ⟨h,r⟩ := long_ok hy x
    rw [← h]
    simp only [Nat.mul_add_div hy, Nat.mul_add_mod, Nat.mod_eq_of_lt r,
      Nat.div_eq_of_lt r, Nat.add_zero, and_self]
  next ht =>
    have h : value y = 0 := by rw [nonzero_ok] at ht; omega
    simp [h,value]

theorem divide_cost {w : ℕ} {x y : Tape} (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (divide x y).cost ≤ 32+x.length*(128*(w+1)) + 16*(w+1) := by
  have hu := long_cost hx hy
  unfold divide
  dsimp only
  split <;> simp only [nonzero_cost] <;> omega

theorem divide_len {w : ℕ} {x y : Tape} (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (divide x y).val.1.length ≤ w ∧ (divide x y).val.2.length ≤ 2*w := by
  have h := long_len x y
  unfold divide
  dsimp only
  split <;> simp only [List.length_nil] <;> omega

/-- Both orders of subtraction give the sign/magnitude difference
and the two comparison flags. Zero has a clear sign. -/
def compare (x y : Tape) : Run (Wire.Word × Bool) :=
  let a := diff x y
  let b := diff y x
  let z := if a.val.1 then b.val.2 else a.val.2
  ⟨((a.val.1,z),!(a.val.1 || b.val.1)),a.cost+b.cost+16⟩

theorem compare_ok (x y : Tape) :
    let o := (compare x y).val
    Wire.read o.1 = (value x : ℤ) - value y ∧
      (o.1.1 = true ↔ value x < value y) ∧ (o.2 = true ↔ value x = value y) := by
  obtain ⟨ha,da⟩ := diff_ok x y
  obtain ⟨hb,db⟩ := diff_ok y x
  cases ea : (diff x y).val.1 <;> cases eb : (diff y x).val.1 <;>
    simp [compare,Wire.read,ea,eb] at ha hb da db ⊢ <;> omega

theorem compare_cost {w : ℕ} {x y : Tape} (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (compare x y).cost ≤ 80*(w+1) := by
  simp only [compare,diff_cost]
  omega

def core (x y : Tape) : Arith → Run Tape
  | .add => add x y
  | .sub => sub x y
  | .mul => times y x
  | .div =>
    let q := divide x y
    ⟨q.val.1,q.cost⟩
  | .mod =>
    let q := divide x y
    ⟨q.val.2,q.cost⟩

theorem core_ok (op : Arith) (x y : Tape) :
    value (core x y op).val = op.act (value x) (value y) := by
  cases op
  · exact add_ok x y
  · exact sub_ok x y
  · exact times_ok x y
  · exact (divide_ok x y).1
  · exact (divide_ok x y).2

theorem core_len {w : ℕ} {x y : Tape} (op : Arith) (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (core x y op).val.length ≤ 3*w+1 := by
  have ht := times_len x y
  have hd := divide_len hx hy
  cases op with
  | sub =>
    simp only [core,sub]
    split <;> simp only [diff_len,List.length_nil] <;> omega
  | _ => simp only [core,add_len] ; omega

theorem core_cost {w : ℕ} {x y : Tape} (op : Arith) (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (core x y op).cost ≤ 32 + x.length*(128*(w+1)) + 64*(w+1) := by
  have ht := times_cost hx hy
  have hd := divide_cost hx hy
  cases op <;> simp only [core,add_cost,sub,diff_cost] <;> omega

/-- Charge the dispatch, both input streams and the complete output stream
in addition to the work of the arithmetic kernel. -/
def execute (op : Arith) (x y : Tape) : Run Tape :=
  let u := core x y op
  ⟨u.val,u.cost + 8*(x.length+y.length+u.val.length+1)⟩

theorem correct (op : Arith) (x y : Tape) :
    value (execute op x y).val = op.act (value x) (value y) := core_ok op x y

theorem cost {w : ℕ} {x y : Tape} (op : Arith) (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (execute op x y).cost ≤ 256*(w+1)^2 := by
  have h := core_cost op hx hy
  have hl := core_len op hx hy
  have ht := Nat.mul_le_mul_right (128*(w+1)) hx
  have hw : 32 + w*(128*(w+1)) + 64*(w+1) + 8*(w+w+(3*w+1)+1) ≤ 256*(w+1)^2 := by
    nlinarith
  simp only [execute]
  omega

theorem simulate {w a b : ℕ} (op : Arith) (ha : a < 2^w) (hb : b < 2^w) :
    let z := execute op (Wire.write w a) (Wire.write w b)
    value z.val = op.act a b ∧ z.cost ≤ 256*(w+1)^2 := by
  exact ⟨by rw [correct,Wire.recover ha,Wire.recover hb],
         cost op (Wire.write_length w a).le (Wire.write_length w b).le⟩

/-- A bounded copy to the destination word. It writes exactly w cells,
padding by zero and discarding no significant digit when the result fits. -/
def copy : ℕ → Tape → Run Tape
  | 0,_ => ⟨[],8⟩
  | w+1,x =>
    let u := copy w x.tail
    ⟨x.headD false :: u.val,u.cost+8⟩

theorem copy_cost (w : ℕ) (x : Tape) : (copy w x).cost = 8*(w+1) := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp only [copy,ih]; omega

theorem copy_eq (w : ℕ) (x : Tape) :
    (copy w x).val = Wire.write w (value x) := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    have h := peel x
    have hbit := Bool.toNat_le (x.headD false)
    have hq : value x / 2 = value x.tail := by omega
    have hb : decide (value x % 2 = 1) = x.headD false := by
      cases he : x.headD false <;> rw [he] at h <;> simp at h ⊢ <;> omega
    simp only [copy,Wire.write,hq,hb,ih]

def port (w : ℕ) (op : Arith) (x y : Tape) : Run Tape :=
  let a := execute op x y
  let b := copy w a.val
  ⟨b.val,a.cost+b.cost⟩

theorem port_eq (w : ℕ) (op : Arith) (x y : Tape) :
    (port w op x y).val = Wire.write w (op.act (value x) (value y)) := by
  simp only [port,copy_eq,correct]

theorem port_cost {w : ℕ} {x y : Tape} (op : Arith) (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (port w op x y).cost ≤ 264*(w+1)^2 := by
  simp only [port,copy_cost]
  have h := cost op hx hy
  nlinarith only [h,Nat.zero_le w,Nat.zero_le (w^2)]

/-- Direct price bridge for an arithmetic gate in the prescribed-entry
program. The input bound follows from ordinary cell soundness. When
the output is bounded too, the destination tape represents the exact
result by `Wire.recover`. -/
theorem ap {u a b : ℕ} (op : Arith) (ha : a ≤ AP.cap u) (hb : b ≤ AP.cap u) :
    let w := AP.wordBits u
    let z := port w op (Wire.write w a) (Wire.write w b)
    z.val = Wire.write w (op.act a b) ∧ z.cost ≤ 512*w^2 := by
  constructor
  · rw [port_eq, Wire.recover (ha.trans_lt (AP.cap_short u)),
      Wire.recover (hb.trans_lt (AP.cap_short u))]
  · have h := port_cost op (Wire.write_length (AP.wordBits u) a).le
      (Wire.write_length (AP.wordBits u) b).le
    exact h.trans (by unfold AP.wordBits; nlinarith only [Nat.zero_le u,Nat.zero_le (u^2)])

theorem signed {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    let r := compare (Wire.write w a) (Wire.write w b)
    Wire.read r.val.1 = (a : ℤ) - b ∧
    value r.val.1.2 = ((a : ℤ) - b).natAbs ∧
    (r.val.1.1 = true ↔ a < b) ∧ (r.val.2 = true ↔ a = b) ∧
    r.cost ≤ 80*(w+1) := by
  have h := compare_ok (Wire.write w a) (Wire.write w b)
  dsimp only at h ⊢
  rw [Wire.recover ha,Wire.recover hb] at h
  refine ⟨h.1,?_,h.2.1,h.2.2,compare_cost (Wire.write_length w a).le
    (Wire.write_length w b).le⟩
  rw [← h.1]
  unfold Wire.read
  split <;> simp

/-- No restriction on the result: use the full output stream, even when
multiplication produces more than one word of significant bits. -/
theorem ap_exact {u a b : ℕ} (op : Arith) (ha : a ≤ AP.cap u) (hb : b ≤ AP.cap u) :
    let w := AP.wordBits u
    let z := execute op (Wire.write w a) (Wire.write w b)
    value z.val = op.act a b ∧ z.cost ≤ 512*w^2 := by
  have h := simulate op (ha.trans_lt (AP.cap_short u)) (hb.trans_lt (AP.cap_short u))
  exact ⟨h.1,h.2.trans (by unfold AP.wordBits; nlinarith only [Nat.zero_le u,Nat.zero_le (u^2)])⟩

/-- Uniform allowance for a block of 64 metered operations in a short
lane. It also allows widths up to three times the nominal width, e.g.
the unreduced product in a modular multiply. -/
theorem block {w t : ℕ} (h : w+1 ≤ 3*(t+8)) :
    64 * (264*(w+1)^2) ≤ (64*(t+8))^3 := by
  have ht := Nat.pow_le_pow_left h 2
  have hu : (t+8)^2 ≤ (t+8)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [mul_pow] at ht ⊢
  omega

end MinPlus.PrimeWord
