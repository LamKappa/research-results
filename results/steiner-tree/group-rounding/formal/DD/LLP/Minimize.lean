import DD.LLP.Projection
import Mathlib.Tactic.FieldSimp
namespace DD.LLP
open Finset
variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def keep (J : Finset I) (c : I → K) (x y : I → K) :=
  if dot J c y < dot J c x then y else x

def cheapest (J : Finset I) (c : I → K) (l : List (I → K)) : I → K :=
  match l with
  | [] => fun _ => 0
  | x::s => s.foldl (keep J c) x

omit [IsStrictOrderedRing K] in
theorem choose_min (J : Finset I) (c : I → K) (l : List (I → K))
    (ne : l ≠ []) :
    cheapest J c l ∈ l ∧ ∀ y ∈ l, dot J c (cheapest J c l) ≤ dot J c y := by
  match l with
  | [] => exact (ne rfl).elim
  | x::s =>
    change s.foldl (keep J c) x ∈ x::s ∧ ∀ y ∈ x::s, dot J c (s.foldl (keep J c) x) ≤ dot J c y
    clear ne
    induction s generalizing x with
    | nil => simp
    | cons u s ih =>
      have inpair : keep J c x u = x ∨ keep J c x u = u := by
        unfold keep;split <;> simp
      have both : dot J c (keep J c x u) ≤ dot J c x ∧ dot J c (keep J c x u) ≤ dot J c u := by
        unfold keep
        split
        · next h => exact ⟨h.le,le_rfl⟩
        · next h => exact ⟨le_rfl,le_of_not_gt h⟩
      rw [List.foldl_cons]
      obtain ⟨m,b⟩ := ih (keep J c x u)
      have h := b _ List.mem_cons_self
      constructor
      · simp only [List.mem_cons] at m ⊢
        rcases m with eq | rest
        · rw [eq]; tauto
        · exact .inr (.inr rest)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact h.trans both.1
        rcases List.mem_cons.mp hy with rfl|hy
        · exact h.trans both.2
        exact b _ (List.mem_cons_of_mem _ hy)

def count (m N : ℕ) := (m+1)*(4*m+1)*N*N

def minimize (J : Finset I) (R : List ((I → K) × K)) (c : I → K) (N : ℕ) :=
  cheapest J c (trials J R c (1/(N:K)) ((1/(N:K))/(4*J.card+1))
    (count J.card N) (fun _ => 0))

theorem weak_minimum {J : Finset I} {R : List ((I → K) × K)} {c z : I → K}
    (tr : ∀ a ∈ R, tame J a.1) (tc : tame J c)
    (hz : ∀ i ∈ J, 0 ≤ z i ∧ z i ≤ 1) (ok : fits J R 0 z)
    (N : ℕ) (hn : 0 < N) :
    let a := minimize J R c N
    fits J R (1/(N:K)) a ∧ (∀ i ∈ J, 0 ≤ a i) ∧
      dot J c a ≤ dot J c z + 1/(N:K) := by
  let ε := 1/(N:K)
  let δ := ε/(4*J.card+1)
  let n := count J.card N
  let start : I → K := fun _ => 0
  have nn : 0 < (N:K) := by exact_mod_cast hn
  have pos : 0 < 4*(J.card:K)+1 := by positivity
  have d : 0 < δ := by unfold δ ε; positivity
  have small : 4*J.card*δ ≤ ε := by
    have eq : (4*J.card+1)*δ = ε := mul_div_cancel₀ _ pos.ne'
    linarith
  have init : squareDist J start z ≤ (J.card:K) := by
    calc
      _ ≤ ∑ _i ∈ J, (1:K) := by
        apply sum_le_sum
        intro i h
        have g := mul_nonneg (hz i h).1 (sub_nonneg.mpr (hz i h).2)
        unfold start; nlinarith [g,(hz i h).2]
      _ = _ := by simp
  have eq : (n:K)*δ*ε = J.card+1 := by
    unfold n count δ ε
    push_cast
    field_simp
  have close : squareDist J start z < (n:K)*δ*ε := by rw [eq];exact init.trans_lt (lt_add_one _)
  let L := trials J R c ε δ n start
  obtain ⟨y,my,cheap⟩ := successful tr tc (fun i h => (hz i h).1) ok d small n close
  have hn : L ≠ [] := List.ne_nil_of_mem my
  obtain ⟨m,le⟩ := choose_min J c L hn
  obtain ⟨valid,nonneg⟩ := members n (x:=start) (fun _ _ => le_rfl) m
  exact ⟨valid,nonneg,(le _ my).trans cheap⟩

end DD.LLP
