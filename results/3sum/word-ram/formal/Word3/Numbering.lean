import Word3.Select
import Word3.RankMinor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The two prefix numbers preceding the high labels name the two
collision scans. Within each carry, all other lanes are indexed in
little endian order. Every low-label search uses the same order. -/
set_option autoImplicit false
namespace Word3.Numbering
open Carry Rank Select

def vectors {α : Type} {b : ℕ} (e : α ≃ Fin b) (d : ℕ) :
    (Fin d → α) ≃ Fin (b^d) :=
  (Equiv.arrowCongr (Equiv.refl (Fin d)) e).trans finFunctionFinEquiv

def patterns (d : ℕ) : Pattern d ≃ Fin (2^d) :=
  vectors finTwoEquiv.symm d

def labels (p d : ℕ) [NeZero p] : Dig p d ≃ Fin (p^d) :=
  vectors (ZMod.finEquiv p).toEquiv.symm d

def option {α : Type} {r : ℕ} (e : α ≃ Fin r) : Option α ≃ Fin (r+1) :=
  (Equiv.optionCongr e).trans (finSuccEquiv r).symm

def lanes (d p h : ℕ) [NeZero p] :
    Lane d (Dig p h) ≃ Fin (2^d*(p^h+2)) :=
  (Equiv.prodCongr (patterns d) (option (option (labels p h)))).trans finProdFinEquiv

variable {α : Type} {r : ℕ}
def order (e : α ≃ Fin r) := (List.finRange r).map e.symm

theorem complete (e : α ≃ Fin r) : Enumeration α (order e) where
  mem i := List.mem_map.mpr ⟨e i,List.mem_finRange _,e.symm_apply_apply i⟩
  uniq := (List.nodup_finRange _).map e.symm.injective

theorem order_size (e : α ≃ Fin r) : (order e).length = r := by
  simp [order]

theorem raw_digit {b : ℕ} (e : α ≃ Fin b) (k : Fin (b^r)) (i : Fin r) :
    (e ((vectors e r).symm k i)).val = k.val / b^i.val % b := by
  change (e (e.symm (finFunctionFinEquiv.symm k i))).val = _
  rw [e.apply_symm_apply]
  rfl

end Word3.Numbering
