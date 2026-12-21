import Word3.ShiftChoice
import Word3.Fill

/-! Reading a partially written matrix. An unread cell is the constant
zero. The physical code neither reads such a cell nor assumes clean
scratch contents. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Schedule
open Ram Orbit Orbit.Shifts
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {k : ℕ}
    {M N baseAt : X → ℕ} {R : (x : X) → Rows (Fin (M x)) (N x) k}

variable {G : Type} [Fintype G] (D : Design G k) {m n : ℕ}

def address (i : Fin m) (j : Fin n) := finProdFinEquiv (i,j)

theorem address_eq (i : Fin m) (j : Fin n) :
    (address i j).val = i.val*n+j.val := by
  change j.val+n*i.val = _
  rw [Nat.mul_comm,Nat.add_comm]

theorem skip (i : Fin m) (j : Fin n) (s : Fin (m*n)) (h : s ≠ address i j) :
    scan D m n s.val i j = scan D m n (s.val+1) i j := by
  have ne : finProdFinEquiv.symm s ≠ (i,j) := fun a =>
    h ((finProdFinEquiv.symm_apply_eq).mp a)
  rw [scan_step D s]
  by_cases first : i = (finProdFinEquiv.symm s).1
  · have second : j ≠ (finProdFinEquiv.symm s).2 :=
      fun e => ne (Prod.ext first.symm e.symm)
    simp only [write,first,Function.update_self,Function.update_of_ne second]
  · simp only [write,Function.update_of_ne first]

theorem before (i : Fin m) (j : Fin n) {s : ℕ} (h : s ≤ (address i j).val) :
    scan D m n s i j = scan D m n 0 i j := by
  induction s with
  | zero => rfl
  | succ t ih =>
    have ht : t < m*n := lt_trans h (address i j).isLt
    have ne : (⟨t,ht⟩ : Fin (m*n)) ≠ address i j := fun e =>
      (Nat.ne_of_lt h) (congrArg Fin.val e)
    exact (skip D i j ⟨t,ht⟩ ne).symm.trans (ih (by omega))

theorem after (i : Fin m) (j : Fin n) {s : ℕ} (h : (address i j).val < s)
    (hs : s ≤ m*n) : scan D m n s i j = 0 := by
  induction hs using Nat.decreasingInduction with
  | self => rw [scan_last];rfl
  | of_succ t ht ih =>
    have ne : (⟨t,ht⟩ : Fin (m*n)) ≠ address i j := fun e =>
      (Nat.ne_of_gt h) (congrArg Fin.val e)
    exact (skip D i j ⟨t,ht⟩ ne).trans (ih (by omega))

def payload (D : Design G k) (m n : ℕ) (z : Fin (m*n)) : ℤ :=
  let a := finProdFinEquiv.symm z
  encode (scan D m n 0 a.1 a.2)

theorem direct_payload (i : Fin m) (j : Fin n) :
    payload D m n (address i j) = encode (scan D m n 0 i j) := by
  simp [payload,address]

theorem current (z : Fin (m*n)) :
    payload D m n z = encode (pick D z (scan D m n (z.val+1))) := by
  let i := (finProdFinEquiv.symm z).1
  let j := (finProdFinEquiv.symm z).2
  have e : address i j = z := finProdFinEquiv.apply_symm_apply _
  have h := before D i j (s:=z.val) (by rw [e])
  change (encode (scan D m n 0 i j):ℤ) = _
  rw [←h,scan_step D z]
  simp [write,i,j,pick]

end Word3.Schedule
