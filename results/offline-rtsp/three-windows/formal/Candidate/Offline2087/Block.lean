import Candidate.Offline2087.Cover

/-! Factoring immutable right-hand arrays out of the grid reduction. Every
cached entry is compared by the kernel to a pack of the full column family. -/
namespace Offline2087.Price

def entry : Nat → Col → Nat
  | 0 => fun _ => 1
  | 1 => fun y => y.a
  | 2 => fun y => y.b
  | 3 => fun y => y.c
  | n+4 =>
    if n<4 then miss n
    else if n<16 then fun y => y.atJ ((n-4)%3)*miss ((n-4)/3) y
    else charge (n-16)

def IsTable (s : List Col) (T : Nat → Nat) :=
  ∀ k < 24, T k = pack (entry k) s

def atX (T : Nat → Nat) (j : Nat) := T (1+j)
def missY (T : Nat → Nat) (l : Nat) := T (4+l)
def termY (T : Nat → Nat) (j l : Nat) := T (8+3*l+j)
def chargeY (T : Nat → Nat) (i : Nat) := T (20+i)
def leftY (T : Nat → Nat) (j l i : Nat) :=
  if j<i then P*T 0-missY T l else missY T l
def rightY (T : Nat → Nat) (j l i : Nat) :=
  if j<i then P*atX T j-termY T j l else termY T j l
def bonusY (T : Nat → Nat) (i j l : Nat) :=
  if j<i ∧ l≤j then termY T j l else 0
def guardY (T : Nat → Nat) := guardBit*T 0

def affine (T : Nat → Nat) (i j k l : Nat) (x : Col) :=
  coeff i j k x * select (guardY T) (x.atJ j*T 0) (atX T j) +
    select (guardY T) (x.atJ j * leftY T j l i) (rightY T j l i) +
    2 * select (guardY T) (bonus i j k x*T 0) (bonusY T i j l)

def checkRow (T : Nat → Nat) (x : Col) (i k l mode : Nat) :=
  let r := priceFactor i mode
  let left := r*7*(affine T i 0 k l x+affine T i 1 k l x+affine T i 2 k l x) +
    PG*(charge i x*T 0 + chargeY T i)
  let right := r*G*((P-miss k x)*T 0+(P*T 0-missY T l)) + 2*PG*rent i*T 0
  flags (guardY T) right left == guardY T

def checkX (T : Nat → Nat) (x : Col) : Bool :=
  (List.range 4).all fun i =>
    (List.range (i+1)).all fun k =>
      (List.range (i+1)).all fun l =>
        checkRow T x i k l 1 && (i != 0 || checkRow T x i k l 0)

def checkAll (T : Nat → Nat) (xs : List Col) := xs.all (checkX T)

namespace IsTable
variable {s : List Col} {T : Nat → Nat}

theorem one (h : IsTable s T) : T 0 = pack (fun _ => 1) s := h 0 (by decide)
theorem guard (h : IsTable s T) : guardY T = guards s := by
  rw [guardY,h.one,uniform];rfl
theorem atJ (h : IsTable s T) {j : Nat} (hj : j < 3) :
    atX T j = pack (fun y => y.atJ j) s := by
  unfold atX;rw [h _ (by omega)]
  match j with
  | 0 | 1 | 2 => rfl
  | _+3 => omega
theorem missEq (h : IsTable s T) {l : Nat} (hl : l ≤ 3) :
    missY T l = pack (miss l) s := by
  unfold missY;rw [h _ (by omega)]
  match l with
  | 0 | 1 | 2 | 3 => rfl
  | _+4 => omega
theorem product (h : IsTable s T) {j l : Nat} (hj : j<3) (hl : l ≤ 3) :
    termY T j l = pack (fun y => y.atJ j*miss l y) s := by
  unfold termY;rw [h _ (by omega)]
  have a : j=0 ∨ j=1 ∨ j=2 := by omega
  have b : l=0 ∨ l=1 ∨ l=2 ∨ l=3 := by omega
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;> rfl
theorem chargeEq (h : IsTable s T) {i : Nat} (hi : i ≤ 3) :
    chargeY T i = pack (charge i) s := by
  unfold chargeY;rw [h _ (by omega)]
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | _+4 => omega
theorem hitEq (h : IsTable s T) {l : Nat} (hl : l ≤ 3) :
    P*T 0-missY T l = pack (fun y => P-miss l y) s := by
  rw [h.one,h.missEq hl,uniform]
  exact subtract (fun y _ => miss_bound y _)
theorem leftEq (h : IsTable s T) (i j : Nat) {l : Nat} (hl : l ≤ 3) :
    leftY T j l i = pack (coeff i j l) s := by
  unfold leftY
  split
  · next e => rw [h.hitEq hl];apply same;intro y _;rw [coeff,ite_eq_left e]
  · next e => rw [h.missEq hl];apply same;intro y _;rw [coeff,ite_eq_right e]
theorem rightEq (h : IsTable s T) (i : Nat) {j l : Nat} (hj : j<3) (hl : l ≤ 3) :
    rightY T j l i = pack (fun y => y.atJ j*coeff i j l y) s := by
  rw [rightY,h.product hj hl,h.atJ hj]
  split
  · next e =>
      rw [scale,subtract (fun y _ => Nat.le_trans
        (Nat.mul_le_mul_left (y.atJ j) (miss_bound y l)) (Nat.le_of_eq (Nat.mul_comm ..)))]
      apply same;intro y _
      rw [coeff,ite_eq_left e,Nat.mul_sub,Nat.mul_comm P]
  · next e => simp only [coeff,ite_eq_right e]
theorem bonusEq (h : IsTable s T) (i : Nat) {j l : Nat} (hj : j<3) (hl : l ≤ 3) :
    bonusY T i j l = pack (bonus i j l) s := by
  rw [bonusY,h.product hj hl]
  split
  · next e =>
      apply same;intro y _
      rw [bonus,ite_eq_left e,Nat.mul_comm]
  · next e => rw [←pack_zero s];apply same;intro y _; rw [bonus,ite_eq_right e]
theorem affineEq (h : IsTable s T) (i k : Nat) (x : Col) {j l : Nat} (hj : j<3)
    (hl : l ≤ 3) : affine T i j k l x = blockTerm s i j k l x := by
  rw [affine,h.guard,h.atJ hj,h.leftEq _ _ hl,h.rightEq _ hj hl,h.bonusEq _ hj hl,h.one]
  rfl

theorem row (h : IsTable s T) (x : Col) {i : Nat} (hi : i ≤ 3) (k : Nat) {l : Nat}
    (hl : l ≤ 3) (mode : Nat) :
    checkRow T x i k l mode = verify s i k l mode x := by
  unfold checkRow
  rw [h.affineEq i k x (j:=0) (by decide) hl,h.affineEq i k x (j:=1) (by decide) hl,
    h.affineEq i k x (j:=2) (by decide) hl,h.guard,h.chargeEq hi,h.hitEq hl,h.one]
  rfl

theorem cert (h : IsTable s T) {xs : List Col} (hx : Legal xs) (hs : Legal s)
    (ok : checkAll T xs = true) : Certified xs s := by
  apply (testBlock_spec hx hs).mp
  simp only [checkAll,testBlock,checkX,testOne,testPair,List.all_eq_true,List.mem_range] at ok ⊢
  intro x mx i hi k hk l hl
  have v := ok x mx i hi k hk l hl
  rw [h.row x (i:=i) (by omega) k (l:=l) (by omega),h.row x (i:=i) (by omega) k
    (l:=l) (by omega)] at v
  exact v

end IsTable

theorem pack_append (f : Col → Nat) (xs ys : List Col) :
    pack f (xs++ys) = pack f xs + 2^(128*xs.length) * pack f ys := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.cons_append,pack,pack,ih,List.length_cons,Nat.mul_add 128,Nat.mul_one,Nat.pow_add]
    unfold radix
    rw [Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm (2^128) (2^(128*xs.length)),Nat.add_assoc]

def assemble (f : Col → Nat) : List Nat → Nat
  | [] => 0
  | i::is => pack f (family i) + (assemble f is <<< (128*(family i).length))

theorem assembled (f : Col → Nat) (a : List Nat) : assemble f a = pack f (a.flatMap family) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [assemble,ih,Nat.shiftLeft_eq,Nat.mul_comm,List.flatMap_cons,pack_append]

end Offline2087.Price
