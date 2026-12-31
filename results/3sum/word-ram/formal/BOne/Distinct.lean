import BOne.Contract
import Word3.OriginalRows
import Mathlib.Data.List.Nodup

/-! §11. Inclusion and exclusion indexed by the original positions.
The two source weights may be different. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace BOne.Single
open Word3 Finset

variable (x : Single) (k : Fin x.len)
abbrev Pos (x : Single) := Fin x.len
def admissiblePair (i j : x.Pos) : Prop := x.val i + x.val j + x.val k = 0 ∧
  i ≠ j ∧ i ≠ k ∧ j ≠ k

theorem nodup : (x.triples k).Nodup :=
  (((List.nodup_finRange x.len).product (List.nodup_finRange x.len)).filter _).filter _

def pairs : Finset (x.Pos × x.Pos) := (x.triples k).toFinset
theorem mem (i j : x.Pos) : (i,j) ∈ x.pairs k ↔ x.admissiblePair k i j := by
  rw [pairs,List.mem_toFinset,x.mem_triples];rfl

theorem pairs_eq : x.pairs k = (univ ×ˢ univ).filter (fun ij : x.Pos × x.Pos =>
    x.val ij.1 + x.val ij.2 + x.val k = 0 ∧ ij.1 ≠ ij.2 ∧ ij.1 ≠ k ∧ ij.2 ≠ k) := by
  ext ⟨i,j⟩
  simp [mem,admissiblePair]

def sum (f g : x.Pos → ℤ) := ∑ ij ∈ x.pairs k, f ij.1*g ij.2

theorem count : x.sum k (fun _ => 1) (fun _ => 1) = ((x.triples k).length:ℤ) := by
  simp [sum,pairs,List.toFinset_card_of_nodup (x.nodup k)]

theorem weights : x.sum k x.f x.g =
    ((x.triples k).map (fun (i,j) => x.f i*x.g j)).sum := by
  rw [← List.sum_toFinset _ (x.nodup k)]
  rfl

section Subtract
variable {I : Type} [DecidableEq I] [Fintype I] (w : I → I → ℤ) (k : I)

omit [Fintype I] in
private theorem per_pair (i j : I) :
    (if i ≠ j ∧ i ≠ k ∧ j ≠ k then w i j else 0) =
      w i j - (if j = i then w i i else 0) - (if i = k then w k j else 0) -
        (if j = k then w i k else 0) + (if i = k then if j = k then 2*w k k else 0 else 0) := by
  by_cases a : i = k
  · subst i
    by_cases b : j = k
    · subst j;simp;omega
    · simp [b,Ne.symm b]
  by_cases b : j = k
  · subst j;simp [a,Ne.symm a]
  by_cases c : i = j
  · subst j;simp [a]
  simp [a,b,c,Ne.symm c]

theorem remove :
    (∑ i, ∑ j, if i ≠ j ∧ i ≠ k ∧ j ≠ k then w i j else 0) =
      (∑ i, ∑ j, w i j) - (∑ i, w i i) - (∑ j, w k j) - (∑ i, w i k) + 2*w k k := by
  simp_rw [per_pair w k]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have e : (∑ i, ∑ j, if i = k then w k j else 0) = ∑ j, w k j := by
    rw [sum_comm];simp
  have e' : (∑ i, ∑ j : I, if i = k then if j = k then 2*w k k else 0 else 0) = 2*w k k := by
    rw [sum_comm];simp
  rw [e,e']
  simp

end Subtract

def cell (f g : x.Pos → ℤ) (i j : x.Pos) :=
  if x.val i+x.val j = -x.val k then f i * g j else 0

def correction (f g : x.Pos → ℤ) (v : ℤ) : ℤ :=
  v - Grouped.mass (fun i => 2*x.val i) (fun i => f i*g i) (-x.val k) -
    f k * Grouped.mass x.val g (-2*x.val k) -
    Grouped.mass x.val f (-2*x.val k) * g k +
    (if x.val k = 0 then 2*f k*g k else 0)

theorem subtract (f g : x.Pos → ℤ) :
    x.correction k f g (Grouped.original x.input (-x.val k) f g) = x.sum k f g := by
  have e : x.sum k f g =
      ∑ i, ∑ j, if i ≠ j ∧ i ≠ k ∧ j ≠ k then x.cell k f g i j else 0 := by
    rw [sum,pairs_eq,sum_filter,sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h : x.val i + x.val j + x.val k = 0 ↔ x.val i + x.val j = -x.val k := by omega
    by_cases b : i ≠ j ∧ i ≠ k ∧ j ≠ k <;> simp [h,b,cell]
  have d : (∑ i, x.cell k f g i i) =
      Grouped.mass (fun i => 2*x.val i) (fun i => f i*g i) (-x.val k) := by
    simp [Grouped.mass,cell,two_mul]
  have a : (∑ j, x.cell k f g k j) = f k * Grouped.mass x.val g (-2*x.val k) := by
    rw [Grouped.mass,mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cell,mul_ite,mul_zero]
    split_ifs <;> first | rfl | omega
  have b : (∑ i, x.cell k f g i k) = Grouped.mass x.val f (-2*x.val k) * g k := by
    rw [Grouped.mass,sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cell,ite_mul,zero_mul]
    split_ifs <;> first | rfl | omega
  have c : 2*x.cell k f g k k = if x.val k = 0 then 2*f k*g k else 0 := by
    simp only [cell,mul_ite,mul_zero,mul_assoc]
    split_ifs <;> first | rfl | omega
  rw [e,remove,d,a,b,c]
  rfl

theorem corrected {out : Ram.Store} (ho : x.input.Rows out) :
    x.correction k (fun _ => 1) (fun _ => 1) (out (4*k.val)) = ((x.triples k).length:ℤ) ∧
    x.correction k x.f x.g (out (4*k.val+1)) =
      ((x.triples k).map (fun (i,j) => x.f i*x.g j)).sum := by
  obtain ⟨hc,hs,_⟩ := ho k
  have h := x.input.matches_sum k (fun _ => 1) (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [hc,hs,h,x.input.matches_sum,Grouped.joined_eq,Grouped.joined_eq]
  exact ⟨(x.subtract k _ _).trans (x.count k),(x.subtract k _ _).trans (x.weights k)⟩

end BOne.Single
