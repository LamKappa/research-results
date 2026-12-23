module

public import OFT.Serial

/-! An initial batch, sequenced in two groups. Each job has work in
exactly one of u and v. Zeros are skipped. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι]

structure Batch (ι : Type) where
  u : ι → ℝ
  v : ι → ℝ
  split : ∀ i, (0 < u i ∧ v i = 0) ∨ (u i = 0 ∧ 0 < v i)

namespace Batch
variable (b : Batch ι)

def p (i : ι) : ℝ := b.u i + b.v i
def Z := ∑ i, b.u i
def W := ∑ i, b.v i

omit [Fintype ι] [LinearOrder ι] in
theorem un (i : ι) : 0 ≤ b.u i := (b.split i).elim (fun h => h.1.le) (fun h => h.1.ge)
omit [Fintype ι] [LinearOrder ι] in
theorem vn (i : ι) : 0 ≤ b.v i := (b.split i).elim (fun h => h.2.ge) (fun h => h.2.le)
omit [Fintype ι] [LinearOrder ι] in
theorem pp (i : ι) : 0 < b.p i := by
  unfold p; rcases b.split i with h|h <;> linarith
omit [LinearOrder ι] in
theorem zn : 0 ≤ b.Z := sum_nonneg fun i _ => b.un i
omit [LinearOrder ι] in
theorem wn : 0 ≤ b.W := sum_nonneg fun i _ => b.vn i

def run : Run ι where
  y i t := piece (prior univ b.u i) (b.u i) t +
    piece (prior univ b.v i) (b.v i) (t-b.Z)
  C i := if 0 < b.u i then prior univ b.u i + b.u i else b.Z + (prior univ b.v i + b.v i)

theorem amount (t : ℝ) : ∑ i, b.run.y i t = piece 0 (b.Z+b.W) t := by
  simp only [run,sum_add_distrib,serial_sum _ b.un,serial_sum _ b.vn]
  have h : piece 0 b.W (t-b.Z) = piece (0+b.Z) b.W t := by simp [piece]
  exact (congrArg (piece 0 b.Z t + ·) h).trans (piece.split _ _ b.zn b.wn)

theorem feasible : Feasible (fun _ => 0) b.p b.run := by
  refine ⟨fun _ => le_rfl,b.pp,?_,?_,?_,?_,?_⟩
  · intro i t ht
    change t ≤ 0 at ht
    simp only [run,piece.start (b.un i) (ht.trans (prior_nn b.un i)),
      piece.start (b.vn i) ((show t-b.Z ≤ 0 by linarith [b.zn]).trans (prior_nn b.vn i)),add_zero]
  · intro i t s h
    exact add_le_add (piece.mono _ _ h) (piece.mono _ _ (sub_le_sub_right h b.Z))
  · intro i t
    exact add_le_add piece.le piece.le
  · intro a c h
    rw [sum_sub_distrib,b.amount,b.amount]
    exact piece.speed _ _ h
  · intro i t
    simp only [run,p]
    rcases b.split i with ⟨h,e⟩|⟨e,h⟩
    · rw [e,ite_eq_left h]
      simp [piece.hits h,show ∀ a z, piece a 0 z = 0 by simp [piece]]
    · rw [e,ite_eq_right (lt_irrefl _)]
      simp only [show ∀ a z, piece a 0 z = 0 by simp [piece],zero_add,piece.hits h]
      constructor <;> intro h' <;> linarith

theorem end_le (i : ι) : b.run.C i ≤ ∑ j, b.p j := by
  have h := prior_le b.un (mem_univ i)
  have h' := prior_le b.vn (mem_univ i)
  simp only [run,p,Z,sum_add_distrib]
  split
  · exact h.trans (le_add_of_nonneg_right b.wn)
  · exact add_le_add le_rfl h'

theorem natural (hp : ∀ i, NatTime (b.p i)) (i : ι) {t : ℝ} (ht : NatTime t) :
    NatTime (b.run.y i t) := by
  have hu (j : ι) : NatTime (b.u j) := by
    rcases b.split j with h|h
    · simpa [p,h.2] using hp j
    · rw [h.1]; exact NatTime.zero
  have hv (j : ι) : NatTime (b.v j) := by
    rcases b.split j with h|h
    · rw [h.2]; exact NatTime.zero
    · simpa [p,h.1] using hp j
  refine (piece.natural (prior_nat hu i) (hu i) ht).add ?_
  have hZ : NatTime b.Z := NatTime.sum fun j _ => hu j
  rcases le_total b.Z t with h|h
  · exact piece.natural (prior_nat hv i) (hv i) (ht.sub hZ h)
  · rw [piece.start (b.vn i) ((sub_nonpos.mpr h).trans (prior_nn b.vn i))]
    exact NatTime.zero

/-- Count delayed short jobs by looking back one minimum length.
At that earlier clock every such job still needs at least a. -/
theorem delayed {a : ℝ} (ha : 0 < a) (hl : ∀ i, a ≤ b.p i) (T : ℝ) :
    (∑ i, bit (T < b.run.C i)) ≤ (∑ i, bit (0 < b.v i)) + 1 + max (b.Z-T) 0/a := by
  have he (i : ι) : a * bit (T < b.run.C i) ≤ a * bit (0 < b.v i) +
      (b.u i - piece (prior univ b.u i) (b.u i) (T-a)) := by
    have hn : 0 ≤ b.u i - piece (prior univ b.u i) (b.u i) (T-a) := sub_nonneg.mpr piece.le
    rcases b.split i with ⟨hu,hv⟩|⟨_,hv⟩
    · rw [hv,bit_no (lt_irrefl (0:ℝ)),mul_zero,zero_add]
      by_cases ht : T < b.run.C i
      · rw [bit_yes ht,mul_one]
        simp only [run, ite_eq_left hu] at ht
        have hp := hl i
        rw [p,hv,add_zero] at hp
        have ee : piece (prior univ b.u i) (b.u i) (T-a) ≤ b.u i-a :=
          (min_le_left _ _).trans (max_le (by linarith) (by linarith))
        linarith
      · rw [bit_no ht,mul_zero]
        exact hn
    · rw [bit_yes hv,mul_one]
      exact (mul_le_of_le_one_right ha.le (bit_le _)).trans (le_add_of_nonneg_right hn)
  have h := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_add_distrib,sum_sub_distrib,serial_sum _ b.un,←mul_sum,←mul_sum] at h
  have h' : b.Z - piece 0 b.Z (T-a) ≤ a + max (b.Z-T) 0 := by
    unfold piece
    have h1 := le_max_left (b.Z-T) 0
    have h2 := le_max_right (b.Z-T) 0
    have h3 := le_max_left (T-a-0) 0
    rw [min_def]
    split <;> linarith
  rw [←sub_le_iff_le_add', le_div_iff₀ ha]
  unfold Z at h' ⊢
  linarith
end Batch
end OFT
