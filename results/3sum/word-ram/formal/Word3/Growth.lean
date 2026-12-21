import Word3.Rule
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Powers independent of instance, length and contents. -/
set_option autoImplicit false
namespace Word3.Ram

def bits (n : ℕ) := (n+2).log2+2

theorem bits_two (n : ℕ) : 2 ≤ bits n := by unfold bits;omega
theorem size_two (n : ℕ) : 2 ≤ n+2 := by omega

theorem fixed {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : i ≤ b^i :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)

theorem raised {b a d : ℕ} (hb : 2 ≤ b) (h : a ≤ d) : b^a ≤ b^d :=
  Nat.pow_le_pow_right (by omega) h

theorem plus_two {h i j b : ℕ} (hb : 2 ≤ b) (hi : i ≤ b^h) (hj : j ≤ b^h) :
    i+j ≤ b^(h+1) := by
  rw [pow_succ']
  exact (Nat.add_le_add hi hj).trans (by rw [←two_mul];exact Nat.mul_le_mul_right _ hb)

theorem plus_bound {a d i j b : ℕ} (hb : 2 ≤ b) (hi : i ≤ b^a) (hj : j ≤ b^d) :
    i+j ≤ b^(a+d+1) :=
  plus_two hb (hi.trans (raised hb (by omega))) (hj.trans (raised hb (by omega)))

theorem times_bound {a d i j b : ℕ} (hi : i ≤ b^a) (hj : j ≤ b^d) :
    i*j ≤ b^(a+d) := (Nat.mul_le_mul hi hj).trans_eq (Nat.pow_add b a d).symm

theorem bits_le {n : ℕ} : bits n ≤ (n+2)^2 := by
  have h := Nat.log2_le_self (n+2)
  have h' := Nat.mul_le_mul_right (n+2) (show 2 ≤ n+2 by omega)
  rw [pow_two]
  unfold bits;omega

theorem bits_poly {n u k : ℕ} (h : u ≤ (n+2)^k) :
    u.log2+1 ≤ bits n * (k+1) := by
  by_cases hu : u=0
  · subst u
    have a := Nat.le_mul_of_pos_right (bits n) (Nat.succ_pos k)
    exact (show Nat.log2 0+1≤2 by decide).trans ((bits_two n).trans a)
  have hn : n+2 < 2^(bits n) := (Nat.log2_lt (by omega : n+2 ≠ 0)).mp (by unfold bits;omega)
  have h' : u < (2^bits n)^(k+1) :=
    (h.trans (raised (by omega) (Nat.le_succ k))).trans_lt (Nat.pow_lt_pow_left hn (by omega))
  rw [←pow_mul] at h'
  exact (Nat.log2_lt hu).mpr h'

variable {A B : Type}

def Bound (s f : A → ℕ) := ∃ d, ∀ x, f x ≤ (s x+2)^d
def Tiny (s f : A → ℕ) := ∃ d, ∀ x, f x ≤ (bits (s x))^d

variable {s f g : A → ℕ}

theorem Bound.add (h : Bound s f) (k : Bound s g) : Bound s (fun x => f x + g x) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a+b+1,fun x => plus_bound (size_two _) (h x) (k x)⟩

theorem Bound.mul (h : Bound s f) (k : Bound s g) : Bound s (fun x => f x * g x) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a+b,fun x => times_bound (h x) (k x)⟩

theorem Bound.of_le (h : Bound s f) (e : ∀ x, g x ≤ f x) : Bound s g := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,fun x => (e x).trans (h x)⟩

theorem Bound.pull (h : Bound s f) (π : B → A) : Bound (s ∘ π) (f ∘ π) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,fun x => h (π x)⟩

theorem Bound.const (s : A → ℕ) (k : ℕ) : Bound s (fun _ => k) :=
  ⟨k,fun _ => fixed (size_two _) _⟩

theorem Bound.pow (h : Bound s f) (i : ℕ) : Bound s (fun x => f x ^ i) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a*i,fun x => (Nat.pow_le_pow_left (h x) i).trans_eq (pow_mul _ _ _).symm⟩

theorem Tiny.add (h : Tiny s f) (k : Tiny s g) : Tiny s (fun x => f x + g x) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a+b+1,fun x => plus_bound (bits_two _) (h x) (k x)⟩

theorem Tiny.mul (h : Tiny s f) (k : Tiny s g) : Tiny s (fun x => f x * g x) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a+b,fun x => times_bound (h x) (k x)⟩

theorem Tiny.of_le (h : Tiny s f) (e : ∀ x, g x ≤ f x) : Tiny s g := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,fun x => (e x).trans (h x)⟩

theorem Tiny.pull (h : Tiny s f) (π : B → A) : Tiny (s ∘ π) (f ∘ π) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,fun x => h (π x)⟩

theorem Tiny.const (s : A → ℕ) (k : ℕ) : Tiny s (fun _ => k) :=
  ⟨k,fun _ => fixed (bits_two _) _⟩

theorem Tiny.pow (h : Tiny s f) (i : ℕ) : Tiny s (fun x => f x ^ i) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a*i,fun x => (Nat.pow_le_pow_left (h x) i).trans_eq (pow_mul _ _ _).symm⟩

theorem Tiny.bound (h : Tiny s f) : Bound s f := by
  obtain ⟨a,h⟩ := h
  exact ⟨2*a,fun x => (h x).trans ((Nat.pow_le_pow_left bits_le _).trans_eq (pow_mul _ _ _).symm)⟩

theorem Bound.bit_size (h : Bound s f) : Tiny s (fun x => (f x).log2+1) := by
  obtain ⟨a,h⟩ := h
  have t : Tiny s (fun x => bits (s x)) := ⟨1,by simp⟩
  exact (t.mul (Tiny.const s (a+1))).of_le fun x => bits_poly (h x)

end Word3.Ram
