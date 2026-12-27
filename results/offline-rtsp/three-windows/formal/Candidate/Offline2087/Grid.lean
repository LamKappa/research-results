import Candidate.Offline2087.Parallel
import Candidate.Offline2087.Table

namespace Offline2087.Price

structure Col where
  a : Nat
  b : Nat
  c : Nat
  deriving Repr, DecidableEq

def Col.atJ (x : Col) : Nat → Nat
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | _ => 0
def Col.legal (x : Col) := x.a ≤ x.b ∧ x.b ≤ x.c ∧ x.c ≤ 30
def seq (a : Nat) := List.range' a (31-a)
def family (a : Nat) := (seq a).flatMap fun b => (seq b).map fun c => Col.mk a b c
def grid := (List.range 31).flatMap family

theorem seq_spec (a b : Nat) : b ∈ seq a ↔ a ≤ b ∧ b ≤ 30 := by
  rw [seq,List.mem_range'_1]; omega

theorem grid_spec (x : Col) : x ∈ grid ↔ x.legal := by
  rcases x with ⟨a,b,c⟩
  simp only [grid,family,List.mem_flatMap,List.mem_map,seq_spec,List.mem_range,
             Col.mk.injEq,Col.legal]
  constructor
  · rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl⟩
    omega
  · rintro ⟨a₁,b₁,c₁⟩
    exact ⟨a,by omega,b,by omega,c,by omega,rfl,rfl,rfl⟩

def Q : Nat := 6000
def P : Nat := 216000000000
def G : Nat := 1200
def PG : Nat := P*G

def miss (k : Nat) (x : Col) : Nat :=
  (if k ≤ 0 then Q-72*x.a else Q) *
  (if k ≤ 1 then Q-72*x.b else Q) *
  (if k ≤ 2 then Q-72*x.c-5*x.a else Q)

def rate (i j t : Nat) := if j < i then L j t else E j t
def charge (i : Nat) (x : Col) :=
  rate i 0 x.a + rate i 1 x.b + rate i 2 x.c

def priceFactor (i mode : Nat) :=
  if i=0 ∧ mode=0 then 7285780000 else 7594370000

theorem col_bound {x : Col} (ok : x.legal) (j : Nat) : x.atJ j ≤ 30 := by
  unfold Col.legal at ok
  unfold Col.atJ
  split <;> omega

theorem miss_bound (x : Col) (k : Nat) : miss k x ≤ P := by
  have a : ∀ v w : Nat, (if k ≤ v then Q-w else Q) ≤ Q :=
    fun v w => by split <;> omega
  have b : (if k ≤ 2 then Q-72*x.c-5*x.a else Q) ≤ Q := by split <;> omega
  exact Nat.mul_le_mul (Nat.mul_le_mul (a _ _) (a _ _)) b

theorem price_bound (i mode : Nat) : priceFactor i mode ≤ 10000000000 := by
  unfold priceFactor;split <;> decide

theorem r_bound {i : Nat} (hi : i ≤ 3) : rent i ≤ 10000000000 := by
  match i with
  | 0 | 1 | 2 | 3 => decide
  | _+4 => omega

def columnsOK (j t : Nat) := decide (E j t ≤ 10000000000 ∧ L j t ≤ 10000000000)
theorem columns_checked :
    [0,1,2].all (fun j => (List.range 31).all (columnsOK j)) = true := by decide +kernel

theorem rates_bound (i j t : Nat) (hj : j ∈ [0,1,2]) (ht : t ≤ 30) :
    rate i j t ≤ 10000000000 := by
  have h := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp columns_checked j hj) t (List.mem_range.mpr (by omega)))
  unfold rate;split <;> grind

theorem charge_bound (i : Nat) {x : Col} (hx : x.legal) : charge i x ≤ 30000000000 := by
  unfold Col.legal at hx
  have a := rates_bound i 0 x.a (by decide) (by omega)
  have b := rates_bound i 1 x.b (by decide) (by omega)
  have c := rates_bound i 2 x.c (by decide) (by omega)
  unfold charge;omega

/-- For a late window use the hit factor on the coordinate maximum;
for an early one use the miss factor. -/
def coeff (i j k : Nat) (x : Col) :=
  if j<i then P - miss k x else miss k x
def bonus (i j k : Nat) (x : Col) :=
  if j<i ∧ k≤j then miss k x * x.atJ j else 0

def term (i j k l : Nat) (x y : Col) :=
  coeff i j k x * max (x.atJ j) (y.atJ j) +
  max (x.atJ j * coeff i j l y) (y.atJ j * coeff i j l y) +
  2 * max (bonus i j k x) (bonus i j l y)

def lhs (i k l mode : Nat) (x y : Col) :=
  priceFactor i mode * 7 *
      (term i 0 k l x y + term i 1 k l x y + term i 2 k l x y) +
      PG * (charge i x + charge i y)
def rhs (i k l mode : Nat) (x y : Col) :=
  priceFactor i mode * G * ((P - miss k x) + (P - miss l y)) + 2*PG*rent i
def Safe (i k l mode : Nat) (x y : Col) := lhs i k l mode x y ≤ rhs i k l mode x y

theorem coeffBound (i j k : Nat) (x : Col) : coeff i j k x ≤ P := by
  unfold coeff;split
  · omega
  · exact miss_bound .. 

theorem bonusBound (i j k : Nat) {x : Col} (hx : x.legal) :
    bonus i j k x ≤ P*30 := by
  unfold bonus
  split
  · exact Nat.mul_le_mul (miss_bound x k) (col_bound hx j)
  · exact Nat.zero_le _

theorem termBound (i j k l : Nat) {x y : Col} (hx : x.legal) (hy : y.legal) :
    term i j k l x y ≤ P*120 := by
  have ax := col_bound hx j
  have ay := col_bound hy j
  have a := Nat.mul_le_mul (coeffBound i j k x) (show max (x.atJ j) (y.atJ j) ≤ 30 by omega)
  have b := Nat.mul_le_mul ax (coeffBound i j l y)
  have d := Nat.mul_le_mul ay (coeffBound i j l y)
  have e := bonusBound i j k hx
  have f := bonusBound i j l hy
  unfold term
  unfold P at *
  omega

theorem lhsBound (i k l mode : Nat) {x y : Col} (hx : x.legal) (hy : y.legal) :
    lhs i k l mode x y < guardBit := by
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul_right 7 (price_bound i mode))
    (Nat.add_le_add (Nat.add_le_add (termBound i 0 k l hx hy) (termBound i 1 k l hx hy))
      (termBound i 2 k l hx hy))
  have e := Nat.mul_le_mul_left PG (Nat.add_le_add (charge_bound i hx) (charge_bound i hy))
  apply Nat.lt_of_le_of_lt (Nat.add_le_add h e)
  decide +kernel

theorem rhsBound {i : Nat} (hi : i ≤ 3) (k l mode : Nat) (x y : Col) :
    rhs i k l mode x y < guardBit := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul_right G (price_bound i mode))
    (show P-miss k x+(P-miss l y) ≤ P+P by omega)
  apply Nat.lt_of_le_of_lt (Nat.add_le_add h (Nat.mul_le_mul_left (2*PG) (r_bound hi)))
  decide +kernel

/-- Packed copies of a rectangular slice, always a *list* of physical columns. -/
def blockTerm (s : List Col) (i j k l : Nat) (x : Col) :=
  let u := pack (fun _ => 1) s
  let g := guards s
  coeff i j k x * select g (x.atJ j*u) (pack (fun y => y.atJ j) s) +
    select g (x.atJ j * pack (coeff i j l) s) (pack (fun y => y.atJ j * coeff i j l y) s) +
    2 * select g (bonus i j k x * u) (pack (bonus i j l) s)

def blockL (s : List Col) (i k l mode : Nat) (x : Col) :=
  priceFactor i mode * 7 *
    (blockTerm s i 0 k l x + blockTerm s i 1 k l x + blockTerm s i 2 k l x) +
    PG * (charge i x * pack (fun _ => 1) s + pack (charge i) s)

def blockR (s : List Col) (i k l mode : Nat) (x : Col) :=
  priceFactor i mode * G *
    ((P-miss k x)*pack (fun _ => 1) s + pack (fun y => P-miss l y) s) +
      2*PG*rent i * pack (fun _ => 1) s

def verify (s : List Col) (i k l mode : Nat) (x : Col) :=
  flags (guards s) (blockR s i k l mode x) (blockL s i k l mode x) == guards s

def Legal (s : List Col) := ∀ y ∈ s, Col.legal y

theorem uniform (s : List Col) (c : Nat) :
    c * pack (fun _ => 1) s = pack (fun _ => c) s := by
  rw [scale]
  simp only [Nat.mul_one]

theorem term_eq {s : List Col} (hs : Legal s) (i j k l : Nat)
    {x : Col} (hx : x.legal) :
    blockTerm s i j k l x = pack (term i j k l x) s := by
  have h₁ : Small s (fun _ => x.atJ j) := fun _ _ =>
    Nat.lt_of_le_of_lt (col_bound hx j) (by decide +kernel)
  have h₂ : Small s (fun y => y.atJ j) := fun y h =>
    Nat.lt_of_le_of_lt (col_bound (hs y h) j) (by decide +kernel)
  have h₃ : Small s (fun y => x.atJ j * coeff i j l y) := fun y _ =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (col_bound hx j) (coeffBound i j l y)) (by decide +kernel)
  have h₄ : Small s (fun y => y.atJ j * coeff i j l y) := fun y h =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (col_bound (hs y h) j) (coeffBound i j l y)) (by decide +kernel)
  have h₅ : Small s (fun _ => bonus i j k x) := fun _ _ =>
    Nat.lt_of_le_of_lt (bonusBound i j k hx) (by decide +kernel)
  have h₆ : Small s (bonus i j l) := fun y h =>
    Nat.lt_of_le_of_lt (bonusBound i j l (hs y h)) (by decide +kernel)
  unfold blockTerm
  dsimp only
  rw [uniform,uniform,scale _ (coeff i j l) _,select_spec h₁ h₂,select_spec h₃ h₄,
     select_spec h₅ h₆,scale,scale,add,add]
  rfl

theorem verify_spec {s : List Col} (hs : Legal s) {i : Nat} (hi : i ≤ 3)
    (k l mode : Nat) {x : Col} (hx : x.legal) :
    verify s i k l mode x = true ↔ ∀ y ∈ s, Safe i k l mode x y := by
  have lEq : blockL s i k l mode x = pack (lhs i k l mode x) s := by
    unfold blockL
    rw [term_eq hs _ _ _ _ hx,term_eq hs _ _ _ _ hx,term_eq hs _ _ _ _ hx,uniform,
      add,add,add,scale,scale,add];rfl
  have rEq : blockR s i k l mode x = pack (rhs i k l mode x) s := by
    unfold blockR
    rw [uniform,uniform,add,scale,add];rfl
  unfold verify
  rw [beq_iff_eq,rEq,lEq]
  exact all_iff (a:=rhs i k l mode x) (b:=lhs i k l mode x)
    (fun y _ => rhsBound hi k l mode x y) (fun y h => lhsBound i k l mode hx (hs _ h))
end Offline2087.Price
