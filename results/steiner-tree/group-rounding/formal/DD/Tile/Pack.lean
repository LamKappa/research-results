import DD.Constants
import KSum.Network
set_option exponentiation.threshold 512
/-!
Exact two-channel evaluator for finite conic combinations. No extraction,
native evaluation or external LP result is used by its soundness theorem.
The low coordinates may have arbitrary signs. Only the remaining support
coordinates are required to have nonnegative values.
-/
namespace DD.Tile
open Finset
def ncell : ℕ := 112
def free : ℕ := 48
def wide : ℕ := 384
def high : ℕ := 2 ^ (wide-1)
def base : ℕ := 2 ^ wide
theorem width : high+high = base := by decide
theorem height : 0 < high := by decide

def word (n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range n, a i * base^i
def pad : ℕ → ℕ
  | 0 => 0
  | n+1 => high + base * pad n
def digit (a i : ℕ) := a / base^i % base

theorem word_succ (n : ℕ) (a : ℕ → ℕ) :
    word (n+1) a = a 0 + base * word n (fun i => a (i+1)) := by
  rw [word, sum_range_succ', word, mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [pow_succ']; ring

theorem pad_def (n : ℕ) : pad n = word n (fun _ => high) := by
  induction n with
  | zero => simp [pad,word]
  | succ n ih => rw [word_succ,pad,ih]

theorem digit_word {n i : ℕ} (hi : i < n) {a : ℕ → ℕ}
    (cap : ∀ j < n, a j < base) :
    digit (word n a) i = a i := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    have lt := cap 0 (by omega)
    rw [word_succ]
    cases i with
    | zero => simp only [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt lt]
    | succ i =>
      have h : (a 0 + base * word n (fun i => a (i+1)))/base =
          word n (fun i => a (i+1)) := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt lt,zero_add]
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,h]
      exact ih (show i < n by omega) (a := fun j => a (j+1)) fun j hj => cap _ (by omega)

theorem test_digit (a i : ℕ) :
    (digit a i).testBit (wide-1) = a.testBit (wide-1 + wide*i) := by
  rw [digit,base,← pow_mul,Nat.testBit_mod_two_pow,←Nat.testBit_add]
  simp only [show wide-1 < wide by decide,decide_true,Bool.true_and]

theorem flagged {z i n : ℕ} (hi : i < n) (ok : z &&& pad n = pad n) :
    high ≤ digit z i := by
  have mark : (pad n).testBit (wide-1+wide*i) = true := by
    rw [← test_digit,pad_def,digit_word hi (a := fun _ => high) (fun _ _ => by decide)]
    exact Nat.testBit_two_pow_self
  have h : (z &&& pad n).testBit (wide-1+wide*i) = true := by rw [ok,mark]
  rw [Nat.testBit_and,mark,Bool.and_true,←test_digit] at h
  exact le_of_not_gt fun e => by
    have w : (digit z i).testBit (wide-1) = false := Nat.testBit_lt_two_pow e
    rw [w] at h; contradiction

structure Packed where
  p : ℕ
  n : ℕ
  cap : ℕ
deriving Inhabited

namespace Packed
def zero : Packed := ⟨0,0,0⟩
def unit (i : ℕ) : Packed := ⟨base^i,0,1⟩
def join (a b : Packed) : Packed := ⟨a.p+b.p,a.n+b.n,a.cap+b.cap⟩
def flip (a : Packed) : Packed := ⟨a.n,a.p,a.cap⟩
def scale (w : ℕ) (a : Packed) : Packed := ⟨w*a.p,w*a.n,w*a.cap⟩

def check (v : Packed) : Bool :=
  v.cap < high && (pad ncell + v.p - v.n) &&& pad ncell == pad ncell &&
    (pad ncell + v.n - v.p) &&& pad free == pad free

def Holds (x : ℕ → ℝ) (v : Packed) (t : ℝ) : Prop :=
  ∃ a b : ℕ → ℕ, v.p = word ncell a ∧ v.n = word ncell b ∧
    (∀ j < ncell, a j + b j ≤ v.cap) ∧
    (∑ j ∈ range ncell, ((a j:ℝ)-b j)*x j) = t

variable {x : ℕ → ℝ} {v w : Packed} {a b : ℝ}

theorem Holds.zero (x : ℕ → ℝ) : Holds x Packed.zero 0 := by
  refine ⟨fun _ => 0,fun _ => 0,?_⟩
  simp [Packed.zero, word]

theorem Holds.unit (x : ℕ → ℝ) {i : ℕ} (hi : i < ncell) : Holds x (Packed.unit i) (x i) := by
  refine ⟨fun j => if i = j then 1 else 0,fun _ => 0,?_,?_,?_,?_⟩
  · simp [word, Packed.unit,ite_mul,hi]
  · simp [Packed.unit,word]
  · intro j _
    simp [Packed.unit];split <;> omega
  · simp [ite_mul,hi]

theorem Holds.flip (h : Holds x v a) : Holds x v.flip (-a) := by
  obtain ⟨p,n,u,t,c,rfl⟩ := h
  refine ⟨n,p,t,u,fun i hi => by rw [Nat.add_comm]; exact c i hi,?_⟩
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem Holds.join (h : Holds x v a) (k : Holds x w b) : Holds x (v.join w) (a+b) := by
  obtain ⟨p,n,u,t,c,rfl⟩ := h
  obtain ⟨s,r,j,l,d,rfl⟩ := k
  refine ⟨fun i => p i+s i,fun i => n i+r i,?_,?_,?_,?_⟩
  · simp only [Packed.join,u,j,word,add_mul,sum_add_distrib]
  · simp only [Packed.join,t,l,word,add_mul,sum_add_distrib]
  · intro i hi
    rw [add_add_add_comm]
    exact Nat.add_le_add (c i hi) (d i hi)
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring

theorem Holds.scale (h : Holds x v a) (k : ℕ) : Holds x (v.scale k) (k*a) := by
  obtain ⟨p,n,u,t,c,rfl⟩ := h
  refine ⟨fun i => k*p i,fun i => k*n i,?_,?_,?_,?_⟩
  · simp only [Packed.scale,u,word,mul_sum,mul_assoc]
  · simp only [Packed.scale,t,word,mul_sum,mul_assoc]
  · intro i hi; rw [← mul_add]; exact Nat.mul_le_mul_left k (c i hi)
  · rw [mul_sum]
    exact sum_congr rfl fun i _ => by push_cast; ring
end Packed
end DD.Tile
