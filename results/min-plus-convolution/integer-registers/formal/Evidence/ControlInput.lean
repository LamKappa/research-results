import Evidence.ControlLoop
import Evidence.ControlScan

namespace MinPlus.Control
open Scalar RealT4
noncomputable section

/-- Traversal of a single little-endian digit string. Each cons node is
inspected, its digit converted and the recursive value doubled and added.
The per-node allowance covers control, copying and ordinary arithmetic. -/
def getBits : List Bool → Run Nat
  | [] => ⟨0,1⟩
  | x::xs =>
    let r := getBits xs
    let v := ((lit 2).times (lit r.val)).plus (lit x.toNat)
    ⟨v.data,r.cost+(v.len+100)^3⟩

structure File where
  words : List Int
  len : Nat
  width : Nat

/-- Compute lengths while streaming. An ordinary magnitude scan supplies
the bit width of a decoded value, including a one-bit zero. -/
def getFile : List Wire.Word → Run File
  | [] => ⟨⟨[],0,1⟩,1⟩
  | a::xs =>
    let r := getFile xs
    let v := getBits a.2
    let z := if a.1 then -(v.val:Int) else v.val
    let w := max (z.natAbs.log2+1) r.val.width
    let l := r.val.len+1
    ⟨⟨z::r.val.words,l,w⟩,
     v.cost+r.cost+((lit v.val).len+(lit w).len+(lit l).len+100)^3⟩

def scale (T : Nat) : List Int → Run (List Nat)
  | [] => ⟨[],1⟩
  | x::xs =>
    let r := scale T xs
    let v := (4*(T:Int)-x).toNat
    ⟨v::r.val, r.cost+((lit x.natAbs).len+(lit T).len+100)^3⟩

structure Context where
  f : Frame
  T : Nat
  slots : Nat

def convert (a b : List Wire.Word) (L : Nat) : Run Context :=
  let x := getFile a
  let y := getFile b
  let m := max x.val.width y.val.width
  let d := depth L
  let N := pad L
  let T := 2^m
  let X := scale T x.val.words
  let Y := scale T y.val.words
  let U := X.val.toArray
  let V := Y.val.toArray
  let f : Frame := ⟨d,m+2*d+5,rd U,fun q => if q < N then 0 else rd V (q-N)⟩
  let slots := if x.val.len = 0 ∨ y.val.len = 0 then 0 else L-1
  -- Arrays are allocated exactly to their computed lengths. Copy both
  -- lists by a single forward pass. The header covers powers of two
  -- (construct a leading one and write the zeros) and loop constants.
  ⟨⟨f,T,slots⟩,x.cost+y.cost+X.cost+Y.cost+(L+1)*unit f⟩

theorem getBits_val (xs : List Bool) : (getBits xs).val = Wire.value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 2*(getBits xs).val+x.toNat = _
    rw [ih]; rfl

theorem getFile_val (a : List Wire.Word) :
    (getFile a).val = ⟨a.map Wire.read, a.length, Signed.width (a.map Wire.read)⟩ := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [getFile,ih,getBits_val,List.map_cons,List.length_cons,Signed.width,Wire.read]

theorem scale_val (T : Nat) (A : List Int) :
    (scale T A).val = A.map (fun x => (4*(T:Int)-x).toNat) := by
  induction A with
  | nil => rfl
  | cons x xs ih => simp only [scale,ih,List.map_cons]

theorem cache (T : Nat) (A : List Int) :
    rd (scale T A).val.toArray = Signed.word T A := by
  funext i
  rw [scale_val]
  by_cases hi : i < A.length
  · simp [rd,Signed.word,hi]
  · simp [rd,Signed.word,hi]

def input (a b : List Wire.Word) : Context :=
  let A := a.map Wire.read
  let D := b.map Wire.read
  ⟨frame A D, Signed.T A D, Signed.slots A D⟩

theorem convert_val (a b : List Wire.Word) : (convert a b (a.length+b.length)).val = input a b := by
  simp only [convert,getFile_val,cache,input,frame,size,Signed.T,Signed.m,
    Signed.slots,List.length_map]
  rfl

def fee (z : Nat) := (1000*(100*((z+2)*3+10)))^3

theorem base_fee (z : Nat) : 1 ≤ fee z := by change 0 < fee z; unfold fee; positivity

theorem fee_mono {z v : Nat} (h : z ≤ v) : fee z ≤ fee v :=
  Nat.pow_le_pow_left (by omega : 1000*(100*((z+2)*3+10)) ≤ 1000*(100*((v+2)*3+10))) _

theorem unit_eq (f : Frame) : unit f = fee f.w := rfl

theorem unit_bound {f : Frame} {z : Nat} (hw : f.w ≤ z) : unit f ≤ fee z :=
  fee_mono hw

theorem fee_le {z s : Nat} (hs : s ≤ 1000*(z+10)) : s^3 ≤ fee z := by
  unfold fee
  exact Nat.pow_le_pow_left (by omega) _

theorem plain {i z : Nat} (hi : i ≤ 2^z) : (lit i).len ≤ z+2 := by
  have h := bits_mono hi
  have e : bits (2^z) = z+1 := by unfold bits; rw [Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < 2)]
  change bits i+1 ≤ _
  omega

theorem base_token (z : Nat) : 1 ≤ token z :=
  by change 0 < token z; unfold token; positivity

theorem token_le {z s : Nat} (h : s ≤ 1000*(z+10)) : s^3 ≤ token z :=
  Nat.pow_le_pow_left h 3

theorem token_margin (z : Nat) : 4*token z ≤ fee z := by
  have ht := Nat.pow_le_pow_left (show 2*(1000*(z+10)) ≤ 1000*(100*((z+2)*3+10)) by omega) 3
  rw [mul_pow] at ht
  unfold fee token
  omega

theorem getBits_token {xs : List Bool} {z : Nat} (h : xs.length ≤ z) :
    (getBits xs).cost ≤ (xs.length+1)*token z := by
  induction xs with
  | nil => simpa [getBits] using base_token z
  | cons x xs ih =>
    rw [List.length_cons] at h
    have he : (getBits xs).val < 2^z := (getBits_val xs).symm ▸
      (Wire.fits xs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have ht := plain he.le
    have hc : (lit x.toNat).len ≤ 2 := by cases x <;> decide
    have hm : ((((lit 2).times (lit (getBits xs).val)).plus (lit x.toNat)).len+100)^3 ≤ token z := by
      apply token_le
      rw [plus_len,times_len]
      have : (lit 2).len = 3 := rfl
      omega
    rw [getBits,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) hm

theorem file_token {a : List Wire.Word} {z : Nat}
    (hw : Wire.width a ≤ z) (hl : a.length ≤ 2^z) :
    (getFile a).cost ≤ (a.length+1)*((z+2)*token z) := by
  induction a with
  | nil =>
    have := base_token z
    simp only [getFile,List.length_nil,zero_add,one_mul]
    exact Nat.mul_pos (by omega) this
  | cons x a ih =>
    rw [List.length_cons] at hl
    have hx : x.2.length ≤ z := (Nat.le_max_left _ _).trans hw
    have ha := ih ((Nat.le_max_right _ _).trans hw) (by omega)
    have he := getBits_token hx
    have hm := (Wire.read_bound (x::a)).trans hw
    have hmx : Signed.width ((x::a).map Wire.read) ≤ 2^z :=
      hm.trans (Nat.lt_two_pow_self (n:=z)).le
    have hv : (getBits x.2).val < 2^z := by
      rw [getBits_val]; exact (Wire.fits _).trans_le (Nat.pow_le_pow_right (by decide) hx)
    have hw' : max ((Wire.read x).natAbs.log2+1) (getFile a).val.width ≤ 2^z := by
      rw [getFile_val]; exact hmx
    have ht : (lit ((getFile a).val.len+1)).len ≤ z+2 := by
      rw [getFile_val]; exact plain hl
    have h1 := plain hv.le
    have h2 := plain hw'
    have h3 := Nat.mul_le_mul_right (token z) (show x.2.length+1 ≤ z+1 by omega)
    rw [getFile,List.length_cons,Nat.succ_mul]
    dsimp only
    have hr : (if x.1 then -((getBits x.2).val : Int) else (getBits x.2).val) =
        Wire.read x := by rw [getBits_val]; rfl
    rw [hr]
    have hn := token_le (z:=z) (s:=(lit (getBits x.2).val).len+
        (lit (max ((Wire.read x).natAbs.log2+1) (getFile a).val.width)).len+
        (lit ((getFile a).val.len+1)).len+100) (by omega)
    rw [show (z+2)*token z = (z+1)*token z+token z by rw [Nat.succ_mul]] at *
    omega

theorem getBits_cost {xs : List Bool} {z : Nat} (h : xs.length ≤ z) :
    (getBits xs).cost ≤ (xs.length+1)*fee z :=
  (getBits_token h).trans (Nat.mul_le_mul_left _ (by have := token_margin z; omega))

theorem file_cost {a : List Wire.Word} {z : Nat}
    (hw : Wire.width a ≤ z) (hl : a.length ≤ 2^z) :
    (getFile a).cost ≤ (a.length+1)*((z+2)*fee z) :=
  (file_token hw hl).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (by have := token_margin z; omega)))

theorem scale_cost {A : List Int} {z T : Nat} (ht : T ≤ 2^z) (ha : Signed.width A ≤ z) :
    (scale T A).cost ≤ (A.length+1)*fee z := by
  induction A with
  | nil => simpa [scale] using base_fee z
  | cons x xs ih =>
    have h := ih ((Nat.le_max_right _ _).trans ha)
    have hx := plain (Signed.mag_lt ha (show x ∈ x::xs by simp)).le
    have hT := plain ht
    rw [scale,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add h (fee_le (by omega))


def inCost (L z : Nat) := (L+2)*((z+2)*fee z) + (L+2)*fee z + (L+1)*fee z

/-- Read the cursor before sizing arrays. The input phase is charged the
full rectangular allowance, even with leading zeros. Keeping the measured
subtotal in the maximum ties the bound to the actual scans, reads and stores.
The extra token per column of the rectangle pays the second pass's raw
address and stack accesses. The compact arrays get independent addresses. -/
def front (a b : List Wire.Word) : Run Context :=
  let s := prescan a b
  let L := s.val.count
  let z := s.val.width
  let r := convert a b L
  let actual := s.cost + span L z * token z + r.cost
  ⟨r.val, max (inCost L z) actual⟩

theorem front_val (a b : List Wire.Word) : (front a b).val = input a b := by
  simp only [front,input_size,convert_val]

theorem convert_cost (a b : List Wire.Word) :
    let L := a.length+b.length
    let z := Wire.B a b
    (convert a b L).cost ≤ span L z * token z + (L+2)*fee z + (L+1)*fee z := by
  dsimp only
  let z := Wire.B a b
  let A := a.map Wire.read
  let D := b.map Wire.read
  have ha : Wire.width a ≤ z := by unfold z Wire.B Wire.digits; omega
  have hb : Wire.width b ≤ z := by unfold z Wire.B Wire.digits; omega
  have hl : a.length+b.length ≤ 2^z :=
    (fits_bits _).le.trans (Nat.pow_le_pow_right (by decide) (by unfold z Wire.B; omega))
  have hA := file_token ha (by omega)
  have hB := file_token hb (by omega)
  have hm : Signed.m A D ≤ z :=
    Nat.max_le.mpr ⟨(Wire.read_bound a).trans ha,(Wire.read_bound b).trans hb⟩
  have hs : Signed.T A D ≤ 2^z := Nat.pow_le_pow_right (by decide) hm
  have hx := scale_cost hs ((Wire.read_bound a).trans ha)
  have hy := scale_cost hs ((Wire.read_bound b).trans hb)
  rw [List.length_map] at hx hy
  have hw : (frame A D).w ≤ z := (Wire.widths a b).2.1
  have hu := Nat.mul_le_mul_left (a.length+b.length+1) (unit_bound hw)
  have he : (convert a b (a.length+b.length)).cost = (getFile a).cost + (getFile b).cost +
      (scale (Signed.T A D) A).cost + (scale (Signed.T A D) D).cost +
      (a.length+b.length+1)*unit (frame A D) := by
    simp only [convert,getFile_val,unit,lane,Frame.u,frame,size,A,D,List.length_map]; rfl
  rw [he]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hA hB) hx) hy) hu).trans ?_
  unfold span
  unfold z
  exact le_of_eq (by ring)

theorem front_exact (a b : List Wire.Word) :
    (front a b).cost = inCost (a.length+b.length) (Wire.B a b) := by
  simp only [front,input_size]
  apply Nat.max_eq_left
  let L := a.length+b.length
  let z := Wire.B a b
  have ht := Nat.mul_le_mul_left (span L z) (token_margin z)
  have he : (L+2)*((z+2)*fee z) = span L z * fee z := by unfold span; ring
  refine (Nat.add_le_add (Nat.add_le_add_right (prescan_cost a b) _) (convert_cost a b)).trans ?_
  change 2*span L z*token z + span L z*token z +
    (span L z*token z + (L+2)*fee z + (L+1)*fee z) ≤ inCost L z
  unfold inCost
  rw [he]
  nlinarith only [ht]

theorem front_cost (a b : List Wire.Word) :
    (front a b).cost ≤ inCost (a.length+b.length) (Wire.B a b) := (front_exact a b).le

/-- The second-pass raw-address charge pays a full address operation
for each column, even on an arbitrarily long all-zero magnitude. -/
theorem front_paid (a b : List Wire.Word) :
    let L := a.length+b.length
    let z := Wire.B a b
    let endPos := (prescan a b).val.pos
    endPos < 2^(2*(z+2)) ∧
    (prescan a b).cost + (endPos+1)*rawStep endPos + (convert a b L).cost ≤
      (front a b).cost := by
  have he := raw_span a b
  have h := (Nat.lt_of_succ_le he).trans (raw_width a b)
  refine ⟨h,?_⟩
  have hc := Nat.mul_le_mul he (address_cost h)
  have hr := Nat.add_le_add_left hc (prescan a b).cost
  apply (Nat.add_le_add_right hr _).trans
  simp only [front,input_size]
  exact Nat.le_max_right _ _

end
end MinPlus.Control
