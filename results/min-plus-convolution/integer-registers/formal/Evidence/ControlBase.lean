import MinPlus.Machine

namespace MinPlus.Control
open RealT4
noncomputable section

abbrev Engine := Nat → List AP.Left → List AP.Right → List AP.Ask → Run (List Int)

def Contract (e : Engine) (p : Nat → Nat → Nat) : Prop :=
  ∀ {f : Frame} {P : Frame.Anchors} {Z : Frame.Choices} {C : Frame.Anchors},
    f.Good → f.Safe P Z C → ∀ s h : Nat,
      let r := e f.u (f.lefts s h) (f.rights s) (f.requests P Z C)
      r.val = IntegerAP.solve f.u (f.lefts s h) (f.rights s) (f.requests P Z C) ∧
      r.cost ≤ p f.n f.u

end
end MinPlus.Control

/-!
The outer machine uses bounded-arity records and ordinary addressed arrays.
A scalar expression's length charge counts its gates and the bit widths of
all leaves. Addition and multiplication grow by at most the sum of the two
input lengths plus one. For a compound gate taking S length units we charge
the cube of S, paying a square for each of at most S ordinary operations.
Control, the record write, and address selection have extra units. `dropLo`
and `digit` are ordinary binary operations with an out-of-range guard.
They never inspect the auxiliary registers of the product engine.
-/
namespace MinPlus.Control
open RealT4
noncomputable section

structure Scalar where
  data : Nat
  len : Nat
  fits : data < 2^len

namespace Scalar

def lit (x : Nat) : Scalar := ⟨x, bits x + 1, (fits_bits x).trans_le (by
  exact Nat.pow_le_pow_right (by decide) (by omega))⟩

def plus (a b : Scalar) : Scalar := ⟨a.data + b.data, a.len+b.len+1, by
  have ha := a.fits.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ b.len))
  have hb := b.fits.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ a.len))
  rw [pow_succ]; omega⟩

def times (a b : Scalar) : Scalar := ⟨a.data * b.data, a.len+b.len+1, by
  rw [pow_succ,pow_add]
  have h := Nat.mul_le_mul a.fits.le b.fits.le
  have : 0 < 2^a.len * 2^b.len := by positivity
  omega⟩

private def narrow (a b : Scalar) (x : Nat) (hx : x ≤ a.data) : Scalar :=
  ⟨x,a.len+b.len+1,hx.trans_lt (a.fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))⟩

def sub (a b : Scalar) := narrow a b (a.data-b.data) (Nat.sub_le _ _)
def quot (a b : Scalar) := narrow a b (a.data/b.data) (Nat.div_le_self _ _)
def rem (a b : Scalar) := narrow a b (a.data%b.data) (Nat.mod_le _ _)
/-- Shift only after checking the short operand bounds. In the positive
branch the divisor has at most a.len bits. No arithmetic is performed on
an unbounded auxiliary register by this definition. -/
def cut (a : Scalar) (s : Nat) : Nat :=
  if s < a.len then a.data / 2^s else 0

theorem cut_eq (a : Scalar) (s : Nat) : cut a s = a.data / 2^s := by
  unfold cut
  split
  · rfl
  · exact (Nat.div_eq_of_lt (a.fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

def dropLo (a b : Scalar) := narrow a b (cut a b.data) (by
  rw [cut_eq]; exact Nat.div_le_self _ _)

theorem drop_eq (a b : Scalar) : (a.dropLo b).data = a.data / 2^b.data :=
  cut_eq _ _

def digit (s a : Scalar) : Scalar :=
  ⟨if s.data = 0 then 0 else (cut a (s.data-1)) % 2, s.len+a.len+5, by
    have he : 2 ≤ 2^(s.len+a.len+5) := by
      simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ s.len+a.len+5 by omega)
    split <;> omega⟩

theorem digit_eq (s a : Scalar) : (s.digit a).data = Frame.dig s.data a.data := by
  simp only [digit,cut_eq,Frame.dig]

/-- Indexed read, including a load of the addressed ordinary word. -/
def load (addr : Scalar) (v : Nat → Nat) : Scalar :=
  ⟨v addr.data, addr.len + (lit (v addr.data)).len + 2,
   (lit (v addr.data)).fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

end Scalar

def lane (f : Frame) := 100 * (f.u + 10)
def unit (f : Frame) := (1000 * lane f)^3

/-- A fixed record produced by a scalar expression forest. A write of the
    finished record and the register containing its address are included. -/
def record {α} (f : Frame) (v : α) (mass : Nat) : Run α :=
  ⟨v, (lane f + mass)^3⟩

theorem charge {α} (f : Frame) (v : α) {m : Nat} (h : m ≤ 999 * lane f) :
    (record f v m).cost ≤ unit f :=
  Nat.pow_le_pow_left (by omega : lane f + m ≤ 1000*lane f) _

/-- A bounded traversal. Each iteration pays for the counter, its test,
the loop branch, the indexed write and the optional array materialization.
An extra charge covers setup and the unsuccessful final guard. -/
def walk {α} (u n : Nat) (body : Nat → Run α) : Run (List α) :=
  let steps := (List.range n).map body
  ⟨steps.map Run.val, u + (steps.map (fun r => r.cost + u)).sum⟩

theorem walk_val {α} (u n : Nat) (body : Nat → Run α) :
    (walk u n body).val = (List.range n).map (fun i => (body i).val) := by
  simp only [walk,List.map_map,Function.comp_def]

theorem walk_cost {α} {u n c : Nat} {body : Nat → Run α}
    (h : ∀ i, i < n → (body i).cost ≤ c) :
    (walk u n body).cost ≤ u+n*(c+u) := by
  unfold walk; dsimp only
  apply Nat.add_le_add_left
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,Nat.succ_mul]
    simp only [List.map_singleton,List.sum_singleton]
    omega

def tab {α} (f : Frame) (body : Nat → Run α) : Run (Table α) :=
  let r := walk (unit f) f.n body
  ⟨r.val.toArray,r.cost⟩

theorem tab_val {α} (f : Frame) (body : Nat → Run α) :
    (tab f body).val = build f.n (fun i => (body i).val) := by
  simp only [tab,walk_val,build]

def rectangle {α} (u n m : Nat) (body : Nat → Nat → Run α) : Run (List α) :=
  let x := walk u n (fun i => walk u m (body i))
  ⟨x.val.flatten,x.cost + n*m*u⟩

theorem rect_val {α} (u n m : Nat) (body : Nat → Nat → Run α) :
    (rectangle u n m body).val = grid n m (fun i j => (body i j).val) := by
  simp only [rectangle,walk_val,grid,List.flatMap_def]

theorem rect_cost {α} {u n m : Nat} {body : Nat → Nat → Run α}
    (h : ∀ i, i < n → ∀ j, j < m → (body i j).cost ≤ u)
    (hn : 0 < n) (hm : 0 < m) :
    (rectangle u n m body).cost ≤ 6*(n*m)*u := by
  have e := walk_cost (u:=u) (n:=n) (body:=fun i => walk u m (body i))
    (fun i hi => walk_cost (h i hi))
  have p : 1 ≤ n*m := Nat.mul_pos hn hm
  have q : n ≤ n*m := Nat.le_mul_of_pos_right _ hm
  refine Nat.add_le_add_right e _ |>.trans ?_
  nlinarith only [Nat.mul_le_mul_right u p, Nat.mul_le_mul_right u q]

def sweep (f : Frame) := f.n * unit f

theorem one (f : Frame) : 1 ≤ f.n := Nat.mul_pos f.np f.bp
theorem unit_le (f : Frame) : unit f ≤ sweep f := Nat.le_mul_of_pos_left _ (one f)

theorem tab_cost {α} {f : Frame} {body : Nat → Run α}
    (h : ∀ i, i < f.n → (body i).cost ≤ unit f) :
    (tab f body).cost ≤ 3*sweep f := by
  apply (walk_cost (u:=unit f) h).trans
  rw [Nat.mul_add]; have := unit_le f; unfold sweep at *; omega

end
end MinPlus.Control
