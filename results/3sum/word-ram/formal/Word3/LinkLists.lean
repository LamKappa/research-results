import Word3.BucketBuild
import Mathlib.Data.List.Range

/-! An occurrence list has one-based record addresses and a null pointer.
Its next words and suffix lengths are stored alongside the input table.
The group order is stable even if all input keys coincide. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

def entries (N : ℕ) (code : ℕ → ℕ) (i z : ℕ) :=
  (List.range' i (N-i)).filter fun a => code a == z

def head : List ℕ → ℕ
  | [] => 0
  | i::_ => i+1

def label (i : ℕ) : ℤ := ((i+1:ℕ):ℤ)

def heads (N : ℕ) (code : ℕ → ℕ) (i z : ℕ) : ℤ := head (entries N code i z)

def row (C j : ℕ) := C + 2*j

def Chain (C N : ℕ) (m : Store) : List ℕ → Prop
  | [] => True
  | i::xs => i < N ∧ m (row C (i+1)) = ((xs.length+1:ℕ):ℤ) ∧
      m (row C (i+1)+1) = (head xs : ℤ) ∧ Chain C N m xs

variable {C N i j z : ℕ} {m n : Store} {xs : List ℕ} {code : ℕ → ℕ}

@[simp] theorem entries_end (N : ℕ) (code : ℕ → ℕ) (z : ℕ) : entries N code N z = [] := by
  simp [entries]

theorem entries_step (hi : i < N) (code : ℕ → ℕ) (z : ℕ) :
    entries N code i z = if code i = z then i::entries N code (i+1) z else entries N code (i+1) z := by
  unfold entries
  rw [show N-i = (N-(i+1))+1 by omega, List.range'_succ, List.filter_cons]
  simp

theorem heads_goal {D : Device} (hb : N ≤ D.limit) (d : ℕ) (code : ℕ → ℕ) :
    Batch.Goal false D d N code label (heads N code) := by
  constructor
  · intro z
    simp [heads,head]
  · intro i hi z _
    rw [heads, Int.natAbs_natCast]
    cases he : entries N code i z with
    | nil => exact Nat.zero_le _
    | cons a as =>
      have ha : a ∈ entries N code i z := he ▸ List.mem_cons_self
      have hs := List.mem_range'.mp (List.mem_filter.mp ha).1
      rw [head]
      omega
  · intro i hi z
    unfold heads
    rw [entries_step hi]
    split <;> rfl

theorem mem_entries (h : i ≤ N) : j ∈ entries N code i z ↔ i ≤ j ∧ j < N ∧ code j = z := by
  rw [entries,List.mem_filter,List.mem_range',beq_iff_eq]
  constructor
  · rintro ⟨⟨u,h1,h2⟩,he⟩
    exact ⟨by omega,by omega,he⟩
  · rintro ⟨h1,h2,he⟩
    exact ⟨⟨j-i,by omega,by omega⟩,he⟩

theorem size (N : ℕ) (code : ℕ → ℕ) (i z : ℕ) :
    (entries N code i z).length ≤ N-i := by
  unfold entries
  exact (List.length_filter_le _ _).trans_eq List.length_range'

theorem ptr_bound (h : Chain C N m xs) : head xs ≤ N := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a xs => exact h.1

theorem length_at (h : Chain C N m xs) (h0 : m C = 0) :
    m (row C (head xs)) = (xs.length:ℤ) := by
  cases xs with
  | nil => simpa only [head,row,Nat.mul_zero,Nat.add_zero,List.length_nil,Int.natCast_zero] using h0
  | cons _ _ => exact h.2.1

theorem Chain.move (h : Chain C N m xs)
    (he : ∀ a ∈ xs, a < N → ∀ b < 2, n (row C (a+1)+b) = m (row C (a+1)+b)) :
    Chain C N n xs := by
  induction xs with
  | nil => exact trivial
  | cons a xs ih =>
    obtain ⟨ha,hc,hn,ht⟩ := h
    exact ⟨ha,(he a List.mem_cons_self ha 0 (by decide)).trans hc,
      (he a List.mem_cons_self ha 1 (by decide)).trans hn,
      ih ht (fun b hb => he b (List.mem_cons_of_mem _ hb))⟩

theorem Chain.frame (h : Chain C N m xs)
    (he : ∀ j, C ≤ j → j < C+2*(N+1) → n j = m j) : Chain C N n xs :=
  h.move fun i _ hi b hb => he _ (by unfold row;omega) (by unfold row;omega)

end Word3.Probe.Link
