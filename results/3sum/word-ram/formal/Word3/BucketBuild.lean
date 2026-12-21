import Word3.Build
import Word3.ZeroBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! The actual build computes the sum, including signed records, or
keeps the first original index. A stored zero is a valid group sum. -/
namespace Word3.Trie.Batch
open Ram

variable {N d s B w : ℕ} {D : Device} {m : Store} {code : ℕ → ℕ} {val : ℕ → ℤ}

def amount (N : ℕ) (code : ℕ → ℕ) (val : ℕ → ℤ) (start z : ℕ) : ℤ :=
  ∑ i : Fin N, if start ≤ i.val ∧ code i.val = z then val i.val else 0

theorem amount_step (hi : i < N) (code : ℕ → ℕ) (val : ℕ → ℤ) (z : ℕ) :
    amount N code val i z = if code i = z then amount N code val (i+1) z + val i
      else amount N code val (i+1) z := by
  let f (j : Fin N) := if j = ⟨i,hi⟩ then (if code i = z then val i else 0) else 0
  have hh : amount N code val i z = amount N code val (i+1) z + ∑ j, f j := by
    unfold amount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : j.val = i
    · have e : j = ⟨i,hi⟩ := Fin.ext he
      subst j
      simp [f]
    · have e : j ≠ ⟨i,hi⟩ := fun h => he (congrArg Fin.val h)
      simp [f,e,show (i ≤ j.val) ↔ (i+1 ≤ j.val) by omega]
  rw [hh]
  simp [f]
  split <;> simp_all

theorem sums (r : Room D s B d N) (a : Data D d N code val)
    (bound : ∀ i < N, (val i).natAbs ≤ w) (cap : N*w ≤ D.limit)
    (recs : Installed m s N code val) (base : m 0 = B) (count : m 6 = N)
    (src : m 7 = s) (depth : m 16 = d) :
    Achieves D (build true) m (price N d)
       fun y => ∃ u, Built B d s N (amount N code val 0) m y u := by
  apply build_run r a _ recs base count src depth
  constructor
  · intro z
    unfold amount
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun h => Nat.not_le.mpr i.isLt h.1)
  · intro i hi z hz
    unfold amount
    apply le_trans _ cap
    have h : (Finset.univ : Finset (Fin N)).card = N := by simp
    conv_rhs => rw [←h]
    apply Word3.Zero.sum_bound
    intro j _
    split
    · exact bound _ j.isLt
    · exact Nat.zero_le _
  · intro i hi z
    exact amount_step hi _ _ _

def earliest (N : ℕ) (code : ℕ → ℕ) (i z : ℕ) : ℤ :=
  match (List.range' i (N-i)).find? (fun j => code j == z) with
  | some j => j+1
  | none => 0

theorem earliest_step (hi : i < N) (code : ℕ → ℕ) (z : ℕ) :
    earliest N code i z = if code i = z then (i:ℤ)+1 else earliest N code (i+1) z := by
  unfold earliest
  rw [show N - i = (N - (i+1))+1 by omega, List.range'_succ, List.find?_cons]
  by_cases h : code i = z
  · simp [h]
  · simp [h,beq_eq_false_iff_ne.mpr h]

theorem earliest_bound (N : ℕ) (code : ℕ → ℕ) (i z : ℕ) :
    (earliest N code i z).natAbs ≤ N := by
  unfold earliest
  split
  · rename_i j e
    have hm := List.mem_range'.mp (List.mem_of_find?_eq_some e)
    omega
  · exact Nat.zero_le _

theorem earliest_some {i j z : ℕ} :
    earliest N code i z = (j:ℤ)+1 →
      i ≤ j ∧ j < N ∧ code j = z := by
  unfold earliest
  split
  · rename_i y e
    have hm := List.mem_range'.mp (List.mem_of_find?_eq_some e)
    have he := List.find?_some e
    simp only [beq_iff_eq] at he
    intro h
    have e' : y = j := by omega
    subst y
    exact ⟨by omega,by omega,he⟩
  · omega

theorem first (r : Room D s B d N) (a : Data D d N code (fun i => (i:ℤ)+1))
    (recs : Installed m s N code (fun i => (i:ℤ)+1)) (base : m 0 = B) (count : m 6 = N)
    (src : m 7 = s) (depth : m 16 = d) :
    Achieves D (build false) m (price N d)
       fun y => ∃ u, Built B d s N (earliest N code 0) m y u := by
  apply build_run r a _ recs base count src depth
  constructor
  · intro z; simp [earliest]
  · intro i _ z _
    obtain ⟨h,_,k⟩ := r.high
    have := r.separate
    exact (earliest_bound _ _ _ _).trans (by omega)
  · intro i hi z
    exact earliest_step hi _ _

end Word3.Trie.Batch
