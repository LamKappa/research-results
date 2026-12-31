import BOne.VectorSites
import Mathlib.Data.Fintype.Pi

/-! Mixed-radix enumeration for a product of nonempty fibres.
Each fibre is taken from a fixed family of finite alphabets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace BOne.Mixed
open Finset
variable {A : Type} (F : A → Type) [∀ i, Fintype (F i)] {d : ℕ}

abbrev Family {d : ℕ} (v : Fin d → A) := (i : Fin d) → F (v i)
def width (v : Fin d → A) := ∏ i, Fintype.card (F (v i))
def base (v : Fin d → A) (k : ℕ) :=
  ∏ i, if i.val < k then Fintype.card (F (v i)) else 1

theorem step (v : Fin d → A) (i : Fin d) :
    base F v (i.val+1) = base F v i.val * Fintype.card (F (v i)) := by
  let pulse := fun j => if j=i then Fintype.card (F (v i)) else 1
  have he : ∏ j, pulse j = Fintype.card (F (v i)) := by simp [pulse]
  calc
    _ = ∏ j : Fin d, (if j.val < i.val then Fintype.card (F (v j)) else 1)*pulse j := by
      apply prod_congr rfl
      intro j _
      by_cases e : j=i
      · simp [e,pulse]
      · have h : j.val ≠ i.val := fun q => e (Fin.ext q)
        simp [pulse,e,show (j.val < i.val+1) ↔ j.val < i.val by omega]
    _ = _ := by rw [prod_mul_distrib,he];rfl

theorem merge {a b x y : ℕ} (h : x%a=y%a) (k : x/a%b=y/a%b) :
    x%(a*b)=y%(a*b) := by
  have z (n : ℕ) : n%(a*b) = n%a + a*(n/a%b) := by
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_mod n a b,Nat.mod_add_div]
  rw [z,z y,h,k]

variable [∀ i, Nonempty (F i)]

def read (v : Fin d → A) (x : ℕ) : Family F v := fun i =>
  (Fintype.equivFin (F (v i))).symm ⟨x/base F v i.val % Fintype.card (F (v i)),
    Nat.mod_lt _ Fintype.card_pos⟩

theorem unique (v : Fin d → A) {x y : Fin (width F v)}
    (a : read F v x.val = read F v y.val) : x=y := by
  have t (k : ℕ) (hk : k ≤ d) : x.val % base F v k = y.val % base F v k := by
    induction k with
    | zero => simp [base,Nat.mod_one]
    | succ k ih =>
      let i : Fin d := ⟨k,hk⟩
      have e := (Fintype.equivFin (F (v i))).symm.injective (congrFun a i)
      rw [step F v i]
      exact merge (ih (by omega)) (congrArg Fin.val e)
  have z := t d le_rfl
  have e : base F v d = width F v := prod_congr rfl fun i _ => ite_eq_left i.isLt
  rw [e,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at z
  exact Fin.ext z

def vectors (v : Fin d → A) : Fin (width F v) ≃ Family F v :=
  Equiv.ofBijective (fun x => read F v x.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => unique F v e,by
        rw [Fintype.card_fin]
        change _ = Fintype.card ((i : Fin d) → F (v i))
        rw [Fintype.card_pi];rfl⟩)

end BOne.Mixed
