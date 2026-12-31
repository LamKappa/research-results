import BOne.Letters

/-! The local incidence tensor stores one entry for every admissible
layer type. The same tensor is reused at every grouped position. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Round
open Finset BOne.Flag Shell

variable {J m s b : ℕ} {P O A B K V : Type} [Field K] [AddCommGroup V] [Module K V]

def chunk (i : Shape J (J*m)) (A : Type) :
    (Fin (J*m) → A) ≃ (Fin m → Fin J → A) where
  toFun v l r := v (deal i (l,r))
  invFun f k := f ((deal i).symm k).1 ((deal i).symm k).2
  left_inv v := by funext k;exact congrArg v ((deal i).apply_symm_apply k)
  right_inv f := by funext l r;simp

variable (N : Names P O (Grid V J)) (g : Change K V J)

def slot (i : Shape J s) (p : Fin s → P) : Names.Keys (Fin s → O) V i :=
  (fun k => N.orbit (p k),fun k => tail (i k) (g (N.tag (p k))))

theorem slot_eq (i : Shape J s) (p q : Fin s → P) :
    slot N g i p = slot N g i q ↔
    ∀ k, N.orbit (p k) = N.orbit (q k) ∧
      tail (i k) (g (N.tag (p k))) = tail (i k) (g (N.tag (q k))) := by
  rw [slot,slot,Prod.mk.injEq,funext_iff,funext_iff,forall_and]

theorem product_eq (i : Shape J (J*m)) (p q : Fin (J*m) → P) :
    slot N g i p = slot N g i q ↔
    ∀ k, slot N g (group i k) (chunk i P p k) = slot N g (group i k) (chunk i P q k) := by
  simp only [slot_eq]
  constructor
  · intro h k l
    exact h (deal i (k,l))
  · intro h j
    obtain ⟨⟨k,l⟩,rfl⟩ := (deal i).surjective j
    exact h k l

def output (hb : b ≤ J) (i : Shape J (J*m)) (hi : coeff (b*(J*m)) i ≠ 0)
    (q : Fin (J*m) → P) (u : Fin m) : Letters O V J b :=
  ⟨⟨group i u,balanced hb i hi u⟩,slot N g (group i u) (chunk i P q u)⟩

variable (combine : A → B → P)

def array (x : Fin J → A) (o : Letters O V J b) (y : Fin J → B) : ℤ :=
  if slot N g o.1.1 (fun j => combine (x j) (y j)) = o.2 then 1 else 0

theorem factor (hb : b ≤ J) (i : Shape J (J*m)) (hi : coeff (b*(J*m)) i ≠ 0)
    (q : Fin (J*m) → P) (x : Fin (J*m) → A) (y : Fin (J*m) → B) :
    (∏ l, array N g combine (chunk i A x l) (output N g hb i hi q l) (chunk i B y l)) =
    if slot N g i (fun t => combine (x t) (y t)) = slot N g i q then 1 else 0 := by
  let p := fun t => combine (x t) (y t)
  by_cases h : slot N g i p = slot N g i q
  · rw [ite_eq_left h]
    exact prod_eq_one fun l _ => ite_eq_left ((product_eq N g i p q).mp h l)
  · rw [ite_eq_right h]
    obtain ⟨l,hl⟩ := not_forall.mp (mt (product_eq N g i p q).mpr h)
    exact prod_eq_zero (mem_univ l) (ite_eq_right hl)

end BOne.Round
