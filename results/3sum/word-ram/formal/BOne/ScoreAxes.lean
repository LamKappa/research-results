import BOne.RowStrings

/-! Output coordinates of a score map. The local coefficient is a
single interpolation coefficient and two indicators for the sources.
All trial-specific tables stay outside the tensor product. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 500000
open scoped Classical
namespace BOne.Score
open Finset Word3.Transform

variable {H E U F C : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
    [DecidableEq E] [DecidableEq U] [Fintype F] {s : ℕ}
    (K : Kernel (E × U) F (·+·))

def zip (E U : Type) (s : ℕ) : ((Fin s → E) × (Fin s → U)) ≃ (Fin s → E × U) where
  toFun a i := (a.1 i,a.2 i)
  invFun v := (fun i => (v i).1,fun i => (v i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def tensor (s : ℕ) : Kernel ((Fin s → E) × (Fin s → U)) (Fin s → F) (·+·) where
  input i a := (K.power (Fin s)).input i (zip E U s a)
  out a i := (K.power (Fin s)).out (zip E U s a) i
  eqn a b c := by
    rw [(K.power (Fin s)).eqn]
    change (if zip E U s (a+b) = zip E U s c then _ else _) = _
    simp

abbrev Row (H F : Type) := (H × H) × F
abbrev Point (H E U : Type) (s : ℕ) := Pt (Fin s → H) (Fin s → E) (Fin s → U)

def proj (q : Pt H E U) := (high q,q.2)
def spike (i : Row H F) (q : Pt H E U) : ℚ :=
  if i.1 = proj q then K.out (low q) i.2 else 0

def toPair (q : Point H E U s) : Fin s → H × H :=
  zip H H s (proj q)

theorem spike_prod (q : Point H E U s) (x : Fin s → H × H) (w : Fin s → F) :
    ∏ i, spike K (x i,w i) (points s q i) =
      if x = toPair q then (tensor K s).out (low q) w else 0 := by
  by_cases h : x = toPair q
  · rw [ite_eq_left h]
    change _ = ∏ i, K.out (low (points s q i)) (w i)
    exact prod_congr rfl fun i _ => ite_eq_left (congrFun h i)
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable [Fintype H] [Fintype E] [Fintype U] [AddCommGroup C]
  (D : Cells (Fin s → H) (Fin s → E) (Fin s → U) C)
  (P : Shifts (Fin s → H) (Fin s → E) (Fin s → U) C)
  (π : (Fin s → U) →+ (Fin s → U))

def scalar (u : Fin s → Row H F) : ℚ :=
  evalLeft D P π (tensor K s) (fun i => (u i).1.1) (fun i => (u i).2) *
  evalRight D P π (tensor K s) (fun i => (u i).1.2) (fun i => (u i).2)

theorem supplier_letters (h : ∀ a, π (π a) = π a) (q : Point H E U s) :
    (∑ j, if post D P π q j then (1:ℚ) else 0) =
    ∑ u, scalar K D P π u * ∏ i, spike K (u i) (points s q i) := by
  rw [supplier D P π (tensor K s) h]
  conv_rhs =>
    rw [← Equiv.sum_comp (zip (H × H) F s), Fintype.sum_prod_type]
  symm
  rw [Fintype.sum_eq_single (toPair q)]
  · refine sum_congr rfl fun w _ => ?_
    change scalar K D P π _ * (∏ i, spike K (toPair q i,w i) (points s q i)) = _
    rw [spike_prod,ite_eq_left rfl];rfl
  · intro x hx
    refine sum_eq_zero fun w _ => ?_
    change scalar K D P π _ * (∏ i, spike K (x i,w i) (points s q i)) = _
    rw [spike_prod,ite_eq_right hx,mul_zero]

end BOne.Score
