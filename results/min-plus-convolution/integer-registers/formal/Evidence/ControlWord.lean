import Evidence.ControlBase
import Evidence.PrimeWord

/-!
Tape refinement of the controller's ordinary scalar arithmetic. Each theorem
compares a fixed tape computation with the result of the corresponding scalar
constructor. The tick scale here counts bit operations. A universal constant
relates that scale to the outer machine's square charges per arithmetic gate.
These constants are not coefficients of the abstract rate in Theorem A.
There is no ordinary bit operation on the engine's large registers.
-/
namespace MinPlus.Control.Scalar
open RealT4 RealT4.Machine
noncomputable section

def binary (op : Arith) (a b : Scalar) : Scalar :=
  match op with
  | .add => a.plus b
  | .sub => a.sub b
  | .mul => a.times b
  | .div => a.quot b
  | .mod => a.rem b

theorem binary_len (op : Arith) (a b : Scalar) :
    (binary op a b).len = a.len+b.len+1 := by cases op <;> rfl

theorem binary_data (op : Arith) (a b : Scalar) :
    (binary op a b).data = op.act a.data b.data := by cases op <;> rfl

/-- Decode a tape from the port. Its length supplies the next width. -/
def fromTape (x : PrimeWord.Tape) : Scalar := ⟨Wire.value x,x.length,Wire.fits x⟩

theorem roundTrip (x : Scalar) : fromTape (Wire.write x.len x.data) = x := by
  have hd : (fromTape (Wire.write x.len x.data)).data = x.data := Wire.recover x.fits
  have hw : (fromTape (Wire.write x.len x.data)).len = x.len := Wire.write_length _ _
  generalize fromTape (Wire.write x.len x.data) = y at *
  cases x; cases y
  simp only at hd hw
  congr

def arithmetic (op : Arith) (a b : Scalar) : Run Scalar :=
  let w := a.len+b.len+1
  let t := PrimeWord.port w op (Wire.write w a.data) (Wire.write w b.data)
  ⟨fromTape t.val, t.cost + 32*(w+1)⟩

theorem arithmetic_ok (op : Arith) (a b : Scalar) :
    (arithmetic op a b).val = binary op a b ∧
    (arithmetic op a b).cost ≤ 512*((binary op a b).len+1)^2 := by
  let w := a.len+b.len+1
  have ha : a.data < 2^w := a.fits.trans_le (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have hb : b.data < 2^w := b.fits.trans_le (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have ht := PrimeWord.port_cost op (Wire.write_length w a.data).le (Wire.write_length w b.data).le
  constructor
  · change fromTape (PrimeWord.port w op (Wire.write w a.data) (Wire.write w b.data)).val = _
    rw [PrimeWord.port_eq,Wire.recover ha,Wire.recover hb,← binary_data op a b]
    unfold w
    rw [← binary_len op a b]
    exact roundTrip _
  · rw [binary_len]
    change (PrimeWord.port w op (Wire.write w a.data) (Wire.write w b.data)).cost +
      32*(w+1) ≤ 512*(w+1)^2
    nlinarith only [ht,Nat.zero_le w,sq_nonneg w]

/-- Perform an addressed shift on ordinary tapes. The comparison runs
first. In the taken branch the divisor has at most a.len bits. In the
other branch the operation is a bounded copy of zero. -/
def guarded (a b : Scalar) : Run Scalar :=
  let w := a.len+b.len+1
  let c := PrimeWord.compare (Wire.write w b.data) (Wire.write w a.len)
  if c.val.1.1 then
    let t := PrimeWord.port w .div (Wire.write w a.data) (Wire.write w (2^b.data))
    ⟨fromTape t.val,c.cost+t.cost+64*(w+1)⟩
  else
    ⟨fromTape (Wire.write w 0),c.cost+64*(w+1)⟩

theorem guarded_ok (a b : Scalar) :
    (guarded a b).val = a.dropLo b ∧
    (guarded a b).cost ≤ 512*((a.dropLo b).len+1)^2 := by
  let w := a.len+b.len+1
  have ha : a.data < 2^w := a.fits.trans_le (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have hb : b.data < 2^w := b.fits.trans_le (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have hl : a.len < 2^w := (Nat.lt_two_pow_self (n:=a.len)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  let c := PrimeWord.compare (Wire.write w b.data) (Wire.write w a.len)
  have hc : c.val.1.1 = true ↔ b.data < a.len := (PrimeWord.signed hb hl).2.2.1
  have hp : c.cost ≤ 80*(w+1) := (PrimeWord.signed hb hl).2.2.2.2
  have he : fromTape (Wire.write w (cut a b.data)) = a.dropLo b := roundTrip (a.dropLo b)
  unfold guarded
  dsimp only
  by_cases h : b.data < a.len
  · rw [ite_eq_left (hc.mpr h)]
    have hd : 2^b.data < 2^w := Nat.pow_lt_pow_right (by decide) (by unfold w; omega)
    have ht := PrimeWord.port_cost .div (Wire.write_length w a.data).le
      (Wire.write_length w (2^b.data)).le
    constructor
    · rw [PrimeWord.port_eq,Wire.recover ha,Wire.recover hd]
      rw [cut,ite_eq_left h] at he
      exact he
    · change c.cost + (PrimeWord.port w .div (Wire.write w a.data)
        (Wire.write w (2^b.data))).cost + 64*(w+1) ≤ 512*(w+1)^2
      nlinarith only [ht,hp,Nat.zero_le w,sq_nonneg w]
  · rw [ite_eq_right (fun hc' => h (hc.mp hc'))]
    rw [cut,ite_eq_right h] at he
    refine ⟨he,?_⟩
    change c.cost+64*(w+1) ≤ 512*(w+1)^2
    nlinarith only [hp,Nat.zero_le w,sq_nonneg w]

def bitTape (s a : Scalar) : Run Nat :=
  let charge := 32*(s.len+a.len+5)
  if s.data = 0 then ⟨0,charge⟩ else
    let p := arithmetic .sub s (lit 1)
    let y := guarded a p.val
    let z := arithmetic .mod y.val (lit 2)
    ⟨z.val.data,p.cost+y.cost+z.cost+charge⟩

theorem bitTape_ok (s a : Scalar) :
    (bitTape s a).val = (s.digit a).data ∧
    (bitTape s a).cost ≤ 4096*((s.digit a).len+1)^2 := by
  by_cases h : s.data = 0
  · simp only [bitTape,ite_eq_left h,digit]
    have hsq : s.len+a.len+5+1 ≤ (s.len+a.len+5+1)^2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right
        (show 0 < s.len+a.len+5+1 by omega) (show 1 ≤ 2 by decide)
    exact ⟨trivial, by omega⟩
  · let p := binary .sub s (lit 1)
    let y := a.dropLo p
    have e := arithmetic_ok .sub s (lit 1)
    have d := guarded_ok a p
    have t := arithmetic_ok .mod y (lit 2)
    have hp : p.len = s.len+2+1 := rfl
    have hy : y.len = a.len+p.len+1 := rfl
    have he := e.2
    have hd := d.2
    have ht := t.2
    change _ ≤ 512*(p.len+1)^2 at he
    change _ ≤ 512*(y.len+1)^2 at hd
    rw [binary_len,show (lit 2).len = 3 by rfl,hy,hp] at ht
    rw [hy,hp] at hd
    rw [hp] at he
    unfold bitTape
    dsimp only
    rw [ite_eq_right h]
    dsimp only
    rw [e.1,d.1,t.1]
    constructor
    · simp only [digit,ite_eq_right h]; rfl
    · change _ ≤ 4096*(s.len+a.len+5+1)^2
      nlinarith only [he,hd,ht,Nat.zero_le s.len,Nat.zero_le a.len,
        Nat.zero_le (s.len*a.len),sq_nonneg s.len,sq_nonneg a.len]

/-- Ordinary tape-backed constructors used when compiling the record streams.
These denotations retain the length charge of their high-level counterparts. -/
def low (a b : Scalar) := (guarded a b).val
def bitAt (s a : Scalar) : Scalar :=
  ⟨(bitTape s a).val,(s.digit a).len, by rw [(bitTape_ok s a).1]; exact (s.digit a).fits⟩

theorem low_eq (a b : Scalar) : low a b = a.dropLo b := (guarded_ok _ _).1
theorem bitAt_eq (s a : Scalar) : bitAt s a = s.digit a := by
  have he := (bitTape_ok s a).1
  unfold bitAt
  simp only [he]

def addWord (a b : Scalar) := (arithmetic .add a b).val
def subWord (a b : Scalar) := (arithmetic .sub a b).val
def mulWord (a b : Scalar) := (arithmetic .mul a b).val
def divWord (a b : Scalar) := (arithmetic .div a b).val
def modWord (a b : Scalar) := (arithmetic .mod a b).val

theorem addWord_eq (a b : Scalar) : addWord a b = a.plus b := (arithmetic_ok .add a b).1
theorem subWord_eq (a b : Scalar) : subWord a b = a.sub b := (arithmetic_ok .sub a b).1
theorem mulWord_eq (a b : Scalar) : mulWord a b = a.times b := (arithmetic_ok .mul a b).1
theorem divWord_eq (a b : Scalar) : divWord a b = a.quot b := (arithmetic_ok .div a b).1
theorem modWord_eq (a b : Scalar) : modWord a b = a.rem b := (arithmetic_ok .mod a b).1

end
end MinPlus.Control.Scalar
