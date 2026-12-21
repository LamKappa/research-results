import Word3.OrbitGreedy
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.Nodup

/-! The coefficient order is row-major and effective for variable
dimensions. Only the fixed alphabet depends on the stock. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit.Shifts
open Finset

variable {G : Type} [Fintype G] {k m n : ℕ}

def alphabet (k : ℕ) : List (Shift k) := univ.toList

def order (m n : ℕ) : List (Fin m × Fin n) :=
  (List.finRange (m*n)).map finProdFinEquiv.symm

theorem order_size (m n : ℕ) : (order m n).length = m*n := by simp [order]

theorem order_full (x : Fin m × Fin n) : x ∈ order m n :=
  List.mem_map.mpr ⟨finProdFinEquiv x,List.mem_finRange _,finProdFinEquiv.symm_apply_apply x⟩

theorem order_unique (m n : ℕ) : (order m n).Nodup :=
  (List.nodup_finRange _).map finProdFinEquiv.symm.injective

theorem order_step (i : Fin (m*n)) :
    (order m n).drop i.val = finProdFinEquiv.symm i :: (order m n).drop (i.val+1) := by
  rw [List.drop_eq_getElem_cons (show i.val < (order m n).length by rw [order_size];exact i.isLt)]
  simp only [order,List.getElem_map,List.getElem_finRange]
  rfl

def cells (m n s : ℕ) := ((order m n).drop s).toFinset

theorem cell_iff (s : ℕ) (x : Fin m × Fin n) :
    x ∈ cells m n s ↔ s ≤ (finProdFinEquiv x).val := by
  rw [cells,List.mem_toFinset,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,h,e⟩
    rw [List.getElem_drop] at e
    simp only [order,List.getElem_map,List.getElem_finRange] at e
    rw [←e,Equiv.apply_symm_apply]
    simp
  · intro h
    let j := finProdFinEquiv x
    have hj : j.val-s < ((order m n).drop s).length := by
      rw [List.length_drop,order_size];unfold j;omega
    refine ⟨_,hj,?_⟩
    rw [List.getElem_drop]
    simp only [order,List.getElem_map,List.getElem_finRange]
    apply (finProdFinEquiv.symm_apply_eq).mpr
    exact Fin.ext (Nat.add_sub_of_le h)

def scan (D : Design G k) (m n s : ℕ) : Rows (Fin m) n k :=
  execute D (alphabet k) ((order m n).drop s)

theorem scan_bound (D : Design G k) (m n : ℕ) :
    Simultaneous D (scan D m n 0) := by
  simp only [scan,List.drop_zero]
  exact execute_correct D _ (fun _ => by simp [alphabet]) _ (order_unique m n) order_full

theorem scan_last (D : Design G k) (m n : ℕ) : scan D m n (m*n) = 0 := by
  rw [scan,List.drop_eq_nil_of_le (order_size m n).le,execute]

theorem scan_step (D : Design G k) (i : Fin (m*n)) :
    let a := (finProdFinEquiv.symm i).1
    let b := (finProdFinEquiv.symm i).2
    let S := cells m n (i.val+1)
    let R := scan D m n (i.val+1)
    scan D m n i.val = write R a b (least (trial D S R a b) 0 (alphabet k)) := by
  dsimp only [scan]
  rw [order_step i,execute]
  rfl

end Word3.Orbit.Shifts
