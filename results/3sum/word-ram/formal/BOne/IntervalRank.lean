import BOne.IntervalCount

/-! A bijection between accepted indices and the contiguous range
of ranks. Its inverse is determined by exactly one count lookup per
binary layer, including the case of an empty left child. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace BOne.Interval
open Finset
variable {n : ℕ} (P : Fin n → Prop) [DecidablePred P]

def state (i : Fin n) (k : ℕ) := node k i*(n+1)+ordinal P i k

def next (n z l : ℕ) :=
  let r := z%(n+1)
  let b := 2*(z/(n+1))
  if r < l then b*(n+1)+r else (b+1)*(n+1)+(r-l)

theorem pair (i : Fin n) (hi : P i) (k : ℕ) :
    state P i k / (n+1) = node k i ∧ state P i k % (n+1) = ordinal P i k := by
  have h : ordinal P i k < n+1 := (bounds P i hi k).trans_le
    ((mass_le P _ _).trans (Nat.le_succ _))
  unfold state
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.succ_pos _),Nat.div_eq_of_lt h,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem descend (i : Fin n) (hi : P i) (k : ℕ) :
    next n (state P i (k+1)) (mass P k (2*(state P i (k+1)/(n+1)))) = state P i k := by
  obtain ⟨e,r⟩ := pair P i hi (k+1)
  rw [e]
  unfold next
  rw [e,r]
  by_cases h : node k i = 2*node (k+1) i
  · rw [ite_eq_left ((pick_left P i hi k).mpr h),ordinal,ite_eq_left h,state,h]
  · have b : node k i = 2*node (k+1) i+1 := by have := step k i;omega
    rw [ite_eq_right (mt (pick_left P i hi k).mp h),ordinal,ite_eq_right h,
      Nat.add_sub_cancel_left,state,b]

theorem bottom (i : Fin n) : state P i 0 / (n+1) = i.val := by
  rw [state,ordinal,node,pow_zero,Nat.div_one,Nat.add_zero,Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem state_inj {i j : Fin n} (hi : P i) (hj : P j) (k : ℕ)
    (e : state P i k = state P j k) : i=j := by
  induction k with
  | zero =>
    apply Fin.ext
    rw [←bottom P i,←bottom P j,e]
  | succ k ih =>
    apply ih
    rw [←descend P i hi k,←descend P j hj k,e]

variable {d : ℕ}
theorem initial (h : n ≤ 2^d) (i : Fin n) : state P i d = ordinal P i d := by
  rw [state,node,Nat.div_eq_of_lt (i.isLt.trans_le h),Nat.zero_mul,Nat.zero_add]

def place (h : n ≤ 2^d) (i : ↥(population P)) : Fin (population P).card :=
  ⟨ordinal P i.1 d,by
    rw [←root P h]
    have a := bounds P i.1 (mem_filter.mp i.property).2 d
    rw [show node d i.1 = 0 from Nat.div_eq_of_lt (i.1.isLt.trans_le h)] at a
    exact a⟩

def order (h : n ≤ 2^d) : ↥(population P) ≃ Fin (population P).card :=
  Equiv.ofBijective (place P h) ((Fintype.bijective_iff_injective_and_card _).mpr (by
    refine ⟨?_,by rw [Fintype.card_coe,Fintype.card_fin]⟩
    intro i j e
    apply Subtype.ext
    apply state_inj P (mem_filter.mp i.property).2 (mem_filter.mp j.property).2 d
    rw [initial P h,initial P h]
    exact congrArg Fin.val e))

def member (h : n ≤ 2^d) (j : Fin (population P).card) := ((order P h).symm j).val

theorem accepts (h : n ≤ 2^d) (j : Fin (population P).card) : P (member P h j) :=
  (mem_filter.mp ((order P h).symm j).property).2

theorem first (h : n ≤ 2^d) (j : Fin (population P).card) :
    state P (member P h j) d = j.val := by
  rw [initial P h]
  exact congrArg Fin.val ((order P h).apply_symm_apply j)

theorem state_le (i : Fin n) (hi : P i) (k : ℕ) :
    state P i k ≤ n*(n+1)+n :=
  Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.div_le_self ..).trans i.isLt.le))
    ((bounds P i hi k).le.trans (mass_le P ..))

end BOne.Interval
