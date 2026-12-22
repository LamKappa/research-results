import RP.Exchange.ArmCount
import Mathlib.Algebra.BigOperators.Fin

namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n : ℕ}
variable (m : ℕ) (R : Finset (Old d b n)) (A : Finset (Leaf d b n)) (i : Arm d b)

def oldRate : Branch n → ℕ
  | .inl j => if j = Fin.last n then m-2 else m
  | .inr (.inl _) => m
  | .inr (.inr _) => m+1

def price : Edge d b n → ℕ := Sum.elim (fun e => oldRate m e.2) (fun _ => m+1)
def bill (P : Research.EdgeSet (Edge d b n)) := ∑ e, if P e then price m e else 0
def fee := bill m (kept R A)
def before (d b n : ℕ) := d*b*(m*(2*n+3))
def unitArm (n : ℕ) := m*(2*n+3)
def refund := ∑ e : Branch n, if (i,e) ∈ R then oldRate m e else 0
def spike : ℕ := if count R i = 1 ∧ (removedSpecial R i).card = 1 then 1 else 0

theorem positive (hm : 4 ≤ m) (e : Edge d b n) : 0 < price m e := by
  rcases e with ⟨i,p|x|u⟩|l <;> simp [price,oldRate] <;> first | omega | (split <;> omega)

theorem arm_cost (n : ℕ) (hm : 4 ≤ m) :
    ∑ e : Branch n, oldRate m e = unitArm m n := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc,Fintype.sum_sum_type]
  simp [oldRate,unitArm]
  nlinarith [Nat.sub_add_cancel (by omega : 2 ≤ m)]

theorem sum_indicator {I : Type} [Fintype I] (f : I → Prop) [DecidablePred f] (c : ℕ) :
    (∑ v, if f v then c else 0) = (univ.filter f).card*c := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem indicator' {I : Type} [Fintype I] [DecidableEq I] (B : Finset I) (c : ℕ) :
    (∑ v, if v ∈ B then c else 0) = B.card*c := by
  rw [sum_indicator]
  simp

theorem refund_eq (hm : 4 ≤ m) :
    refund m R i + 2*lastCut R i = m*count R i + (removedSpecial R i).card := by
  unfold refund
  rw [Fintype.sum_sum_type,Fin.sum_univ_castSucc]
  have hs : (∑ j : Fin n, if (i,Sum.inl j.castSucc) ∈ R then
      oldRate m (Sum.inl j.castSucc) else 0) = (ordinary R i).card*m := by
    simp only [oldRate,Fin.castSucc_ne_last,ite_false]
    exact sum_indicator (fun j : Fin n => sp i j.castSucc ∈ R) m
  have he : (∑ t : Tip n, if (i,Sum.inr t) ∈ R then oldRate m (Sum.inr t) else 0) =
      (removedTips R i).card*m + (removedSpecial R i).card := by
    have hd := sum_indicator (fun t : Tip n => leafId (i,t) ∈ R) m
    have hu := sum_indicator (fun u : Bool => leafId ((i,Sum.inr u) : Leaf d b n) ∈ R) 1
    rw [mul_one] at hu
    unfold removedTips removedSpecial
    rw [← hd, ← hu,Fintype.sum_sum_type,Fintype.sum_sum_type,add_assoc,← sum_add_distrib]
    simp only [oldRate,leafId]
    congr 1
    apply sum_congr rfl
    intro u _
    by_cases hh : (i,Sum.inr (Sum.inr u)) ∈ R <;> simp [hh]
  rw [hs,he,count,missingStem,lastCut]
  simp only [oldRate,ite_true,sp]
  by_cases hx : (i,Sum.inl (Fin.last n)) ∈ R <;> simp only [hx,ite_true,ite_false] <;>
    nlinarith [Nat.sub_add_cancel (by omega : 2 ≤ m)]

theorem charges (hm : 4 ≤ m) :
    fee m R A + (∑ j, refund m R j) = before m d b n + A.card*(m+1) := by
  unfold fee bill
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have ha : (∑ x : Leaf d b n, if kept R A (.inr x) then price m (.inr x) else 0) =
      A.card*(m+1) := by
    simp only [kept_new,price,Sum.elim_inr]
    exact indicator' A (m+1)
  rw [ha,add_right_comm,← sum_add_distrib]
  congr 1
  calc
    _ = ∑ _i : Arm d b, unitArm m n := by
      apply sum_congr rfl
      intro j _
      rw [refund,← sum_add_distrib,← arm_cost m n hm]
      apply sum_congr rfl
      intro v _
      simp only [kept_old,price,Sum.elim_inl]
      split_ifs <;> simp_all
    _ = _ := by rw [sum_const,card_univ,arm_size,nsmul_eq_mul,Nat.cast_id]; rfl

theorem price_T (hm : 4 ≤ m) : fee m (∅ : Finset (Old d b n)) ∅ = before m d b n := by
  simpa [refund] using charges m (∅ : Finset (Old d b n)) ∅ hm

theorem price_F : fee m (univ : Finset (Old d b n)) univ = d*b*(n+2)*(m+1) := by
  unfold fee bill
  rw [Fintype.sum_sum_type]
  simp only [kept_old,kept_new,mem_univ,not_true_eq_false,ite_false,ite_true,price,Sum.elim_inr,
    sum_const_zero,zero_add,sum_const,card_univ,leaf_size,nsmul_eq_mul,Nat.cast_id]

theorem cheap_piece_count : count R i ≤ 2*load R i := by
  unfold count
  have := stem_bound R i
  have := deleted_bound R i
  omega

theorem piece_margin (hc : 0 < count R i) : count R i + 1 ≤ 2*load R i := by
  have h₁ := deleted_bound R i
  have h₂ := stem_bound R i
  have h₃ := early_special_bound R i
  have h₄ := lastCut_le R i
  by_cases h : 0 < missingStem R i ∧ (removedSpecial R i).card < 2
  · have := attachment R i h.1 h.2
    unfold count at *
    omega
  unfold count missingStem at *
  omega

theorem double_margin (hc : 1 < count R i) (hs : 0 < (removedSpecial R i).card)
    (hl : lastCut R i = 0) : count R i + 2 ≤ 2*load R i := by
  have h₁ := deleted_bound R i
  have h₂ := early_special_bound R i
  by_cases h : 0 < missingStem R i ∧ (removedSpecial R i).card < 2
  · have := attachment R i h.1 h.2
    unfold count missingStem at *
    omega
  unfold count missingStem at *
  omega

theorem no_spike (h : (removedSpecial R i).card = 0) : spike R i = 0 := by simp [spike,h]
theorem spike_le : spike R i ≤ 1 := by unfold spike;split <;> omega

theorem arm_margin (hm : 4 ≤ m) (hc : 0 < count R i) :
    refund m R i + m ≤ 2*m*load R i + spike R i := by
  have h := refund_eq m R i hm
  have hs := specials_le R i
  have hx := Nat.mul_le_mul_left m (piece_margin R i hc)
  by_cases hh : 1 < count R i ∧ 0 < (removedSpecial R i).card ∧ lastCut R i = 0
  · have hh' := Nat.mul_le_mul_left m (double_margin R i hh.1 hh.2.1 hh.2.2)
    nlinarith
  have hr : (removedSpecial R i).card ≤ (removedTips R i).card := by
    apply card_le_card_of_injOn (fun u => Sum.inr u)
    · exact fun _ ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
    · exact fun _ _ _ _ h' => Sum.inr.inj h'
  have hu : (removedTips R i).card ≤ count R i := Nat.le_add_left _ _
  have hp : (removedSpecial R i).card ≤ 2*lastCut R i + spike R i := by
    unfold spike
    split <;> omega
  nlinarith

theorem no_deletion (hc : count R i = 0) (hm : 4 ≤ m) : refund m R i = 0 := by
  have h := refund_eq m R i hm
  rw [hc,mul_zero,zero_add] at h
  have hs : (removedSpecial R i).card ≤ (removedTips R i).card := by
    apply card_le_card_of_injOn (fun u => Sum.inr u)
    · exact fun _ hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    · exact fun _ _ _ _ h' => Sum.inr.inj h'
  unfold count at hc
  omega

end
end Exchange
