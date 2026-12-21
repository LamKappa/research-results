import Word3.KronExecutable
import Word3.Denom

/-!
Single-window rectangular integer kernels. All static tables act one digit at
a time. No table of length R^d is supplied for the embeddings. Positions of
the compact input/output slabs are frequency-major.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {a b c R d : ℕ}

/-- Natural-order digit embedding. -/
def spread (e : Fin a ↪ Fin R) (d : ℕ) : Index a d ↪ Index R d where
  toFun x := fun k => e (x k)
  inj' := fun _ _ h => funext fun k => e.injective (congrFun h k)

@[simp] theorem spread_apply (e : Fin a ↪ Fin R) (x : Index a d) (i : Fin d) :
    spread e d x i = e (x i) := rfl

def widen (e : Fin a ↪ Fin R) (x : Vec a d) : Vec R d :=
  Denom.pad (spread e d) x

def select (e : Fin c ↪ Fin R) (y : Vec R d) : Vec c d :=
  fun z => y (spread e d z)

theorem offset_cons (x : Index a d) (j : Fin a) :
    offset (Fin.cons j x : Index a (d+1)) = j.val + a * offset x := by
  rw [offset, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ,
    Fin.val_succ, offset, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem spread_cons (e : Fin a ↪ Fin R) (x : Index a d) (j : Fin a) :
    spread e (d+1) (Fin.cons j x) = Fin.cons (e j) (spread e d x) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem reach {i : ℕ} (hi : i < a^d) : ∃ x : Index a d, offset x = i := by
  by_cases h : 0 < a
  · exact offset_surjective h hi
  · cases d with
    | zero =>
      refine ⟨fun k => Fin.elim0 k, ?_⟩
      simp [offset] at hi ⊢
      omega
    | succ d => simp [Nat.eq_zero_of_not_pos h] at hi

theorem offset_injective {x y : Index a d} (h : offset x = offset y) : x = y := by
  funext k
  have ha : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) (x k).isLt
  exact congrFun ((asFin_bijective ha d).1 (Fin.ext h)) k

theorem widen_bounded {x : Vec a d} {X : ℕ} (e : Fin a ↪ Fin R) (hx : Bounded x X) :
    Bounded (widen e x) X := Denom.pad_bounded (spread e d) hx

/-- A finite literal dispatch. The no-match path preserves the previous
    output, so both arms have the same cost. Slots 11/12/13 are key/result/test. -/
def lookupStep (e : Fin a ↪ Fin R) (j : Fin a) : Code :=
  .seq (.atom (.const 13 (j.val : ℤ))) (.seq (.atom (.bin 13 .eq 11 13))
    (.test 13 (.atom (.copy 12 12)) (.atom (.const 12 ((e j).val : ℤ)))))

def lookup (e : Fin a ↪ Fin R) : List (Fin a) → Code
  | [] => .skip
  | j :: js => .seq (lookupStep e j) (lookup e js)

/-- Read the next digit of the small-radix coordinate in 5. Append its
    image to the accumulated rank offset in 8, with multiplier in 7. -/
def digitStep (e : Fin a ↪ Fin R) : Code :=
  .seq (line [.bin 11 .mod 5 9, .const 12 0])
    (.seq (lookup e (List.finRange a))
      (line [.bin 12 .mul 12 7, .bin 8 .add 8 12, .bin 5 .div 5 9,
        .bin 7 .mul 7 10, .bin 6 .sub 6 28]))

def translate (e : Fin a ↪ Fin R) : Code :=
  .seq (line [.copy 5 4, .copy 6 0, .const 7 1, .const 8 0, .const 9 (a : ℤ),
        .const 10 (R : ℤ)]) (.loop 6 (digitStep e))

def digitCost (a : ℕ) := 128+54*a
def translateCost (a d : ℕ) := 107+d*digitCost a

inductive Direction where
  | pad | read

def fromReg : Direction → ℕ
  | .pad => 4
  | .read => 8

def toReg : Direction → ℕ
  | .pad => 8
  | .read => 4

def deposit (dir : Direction) (src dst : ℕ) : Code :=
  line [.bin 14 .add src (fromReg dir), .load 15 14,
        .bin 14 .add dst (toReg dir), .store 14 15]

def item (dir : Direction) (e : Fin a ↪ Fin R) (src dst : ℕ) : Code :=
  .seq (.atom (.bin 4 .sub 4 28)) (.seq (translate e) (deposit dir src dst))

def transfer (dir : Direction) (e : Fin a ↪ Fin R) (src dst len : ℕ) : Code :=
  .seq (.atom (.copy 4 len)) (.loop 4 (item dir e src dst))

def transferCost (a d : ℕ) := 20 + a^d * (198+d*digitCost a)

def wipe (dst : ℕ) : Code :=
  .seq (line [.copy 4 20, .const 6 0])
    (.loop 4 (line [.bin 4 .sub 4 28, .bin 14 .add dst 4, .store 14 6]))

def expand (e : Fin a ↪ Fin R) (src dst len : ℕ) : Code :=
  .seq (wipe dst) (transfer .pad e src dst len)

def expandCost (R a d : ℕ) := 39+56*R^d + transferCost a d + 1

/-- Public header: 0 = d, 1/2/3 = the rank window pointers, 16 = number
    of frequencies and 17/18/19 = the compact left/right/result pointers.
    4..15 and 20..28 are scratch. 28 holds one while moving data. -/
def start (R a b c : ℕ) : Code :=
  .seq (line [.const 20 1, .const 21 1, .const 22 1, .const 23 1, .copy 4 0,
    .const 5 (R : ℤ), .const 6 (a : ℤ), .const 7 (b : ℤ), .const 8 (c : ℤ),
    .const 28 1]) (.seq (.loop 4
      (line [.bin 20 .mul 20 5, .bin 21 .mul 21 6, .bin 22 .mul 22 7,
        .bin 23 .mul 23 8, .bin 4 .sub 4 28])) (.atom (.copy 24 16)))

def advance : Code :=
  line [.bin 24 .sub 24 28,
    .bin 25 .mul 24 21, .bin 25 .add 17 25,
    .bin 26 .mul 24 22, .bin 26 .add 18 26,
    .bin 27 .mul 24 23, .bin 27 .add 19 27]

/-- Only the two physical modes of the earlier integer implementation. -/
inductive Mode (R : ℕ) where
  | one (M : Mat R)
  | three (A B C : Mat R)

def Mode.code : Mode R → Code
  | .one M => transform 1 M
  | .three A B C => batch A B C

def Mode.apply (op : Mode R) (x y : Vec R d) : Vec R d :=
  match op with
  | .one M => action M x
  | .three A B C => contract A B C x y

structure Spec (a b c R : ℕ) where
  left : Fin a ↪ Fin R
  right : Fin b ↪ Fin R
  result : Fin c ↪ Fin R
  mode : Mode R

def Spec.value (T : Spec a b c R) (x : Vec a d) (y : Vec b d) : Vec c d :=
  select T.result (T.mode.apply (widen T.left x) (widen T.right y))

/-- In unary mode the two compact operands may alias. The second expand
    is retained to make the shared layout and loop exactly the same. -/
def Spec.window (T : Spec a b c R) : Code :=
  .seq (expand T.left 25 1 21)
    (.seq (expand T.right 26 2 22) (.seq T.mode.code (transfer .read T.result 1 27 23)))

def Spec.program (T : Spec a b c R) : Code :=
  .seq (start R a b c) (.loop 24 (.seq advance T.window))

end Word3.Stream
