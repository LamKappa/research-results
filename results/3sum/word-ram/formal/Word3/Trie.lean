import Word3.Loop

/-! A reusable binary directory in an ordinary interval of short words.
Nodes have two successor words and a data word. Index zero is a shared
empty node. Positive mathematical names are paths with a leading one.
These names are specification indices, not physical addresses. -/
namespace Word3.Trie
open Ram

def descend : Nat → Nat → Nat → Nat
  | 0, p, _ => p
  | k+1, p, x => descend k (2*p+x%2) (x/2)

def key (d x : Nat) := descend d 1 x

theorem desc_inj {d a b x y : Nat} (hx : x < 2^d) (hy : y < 2^d)
    (he : descend d a x = descend d b y) : a = b ∧ x = y := by
  induction d generalizing a b x y with
  | zero => simp only [Nat.pow_zero] at hx hy; rw [descend,descend] at he; omega
  | succ d ih =>
    rw [Nat.pow_succ] at hx hy
    rw [descend,descend] at he
    obtain ⟨h₁,h₂⟩ := ih (by omega : x/2 < 2^d) (by omega : y/2 < 2^d) he
    omega

theorem key_inj {d x y : Nat} (hx : x < 2^d) (hy : y < 2^d)
    (he : key d x = key d y) : x = y := (desc_inj hx hy he).2

theorem desc_pos {p : Nat} (hp : 0 < p) (d x : Nat) : 0 < descend d p x := by
  induction d generalizing p x with
  | zero => exact hp
  | succ d ih => exact ih (by omega : 0 < 2*p+x%2) _

structure Directory where
  top : Nat
  ptr : Nat → Nat
  empty : ptr 0 = 0
  root : ptr 1 = 1
  bound : ∀ p, ptr p ≤ top
  inject : ∀ p q, ptr p = ptr q → 0 < ptr p → p = q

def edge (B u bit : Nat) := B + 3*u + bit
def field (B u : Nat) := edge B u 2
def past (B u : Nat) := edge B (u+1) 0

def content (B : Nat) (t : Directory) (m : Store) (p : Nat) := m (field B (t.ptr p))

structure Holds (B : Nat) (t : Directory) (m : Store) : Prop where
  null : ∀ i < 3, m (edge B 0 i) = 0
  jump : ∀ p, 0 < p → ∀ i < 2, m (edge B (t.ptr p) i) = (t.ptr (2*p+i):Int)

def init : Directory where
  top := 1
  ptr p := if p = 1 then 1 else 0
  empty := rfl
  root := rfl
  bound := by intro p;split <;> omega
  inject := by intro p q;split <;> split <;> omega

variable {B p b : Nat} {t u : Directory} {m n : Store}

theorem Directory.top_pos (t : Directory) : 0 < t.top := by
  have h := t.bound 1
  rw [t.root] at h
  exact h

theorem empty_content (h : Holds B t m) {q : Nat} (eq : t.ptr q = 0) :
    content B t m q = 0 := by
  rw [content,eq];exact h.null 2 (by decide)

theorem no_child (h : Holds B t m) (hp : 0 < p) (he : t.ptr p = 0) (hb : b < 2) :
    t.ptr (2*p+b) = 0 := by
  have j := h.jump p hp b hb
  rw [he,h.null _ (by omega)] at j
  omega

def grow (t : Directory) (p b : Nat) (hp : 0 < p) : Directory where
  top := t.top+1
  ptr x := if x=2*p+b then t.top+1 else t.ptr x
  empty := by rw [ite_eq_right (by omega),t.empty]
  root := by rw [ite_eq_right (by omega),t.root]
  bound := by intro x; have := t.bound x; split <;> omega
  inject := by
    intro x y
    have hx := t.bound x
    have hy := t.bound y
    split <;> split <;> intro e g <;> first | omega | exact t.inject _ _ e g

def link (B : Nat) (t : Directory) (p b : Nat) (m : Store) :=
  Ram.set m (edge B (t.ptr p) b) ((t.top+1:Nat):Int)

def create (B : Nat) (t : Directory) (p b : Nat) (m : Store) :=
  Ram.set (Ram.set (Ram.set (link B t p b m)
    (edge B (t.top+1) 0) 0) (edge B (t.top+1) 1) 0) (edge B (t.top+1) 2) 0

theorem create_new (B : Nat) (t : Directory) (p b : Nat) (m : Store) (i : Nat) (hi : i < 3) :
    create B t p b m (edge B (t.top+1) i) = 0 := by
  unfold create Ram.set edge
  split <;> first | omega | split <;> first | omega | split <;> omega

theorem create_old {r i : Nat} (hr : r ≤ t.top) (hi : i < 3) :
    create B t p b m (edge B r i) = link B t p b m (edge B r i) := by
  unfold create Ram.set edge
  split <;> first | omega | split <;> first | omega | split <;> omega

end Word3.Trie
