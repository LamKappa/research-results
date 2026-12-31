import RP.Ticket.Petal
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] {k m d : ℕ} {F : Fam I}

def frac (d : ℕ) : ℚ := 1/d
def tries (k d m : ℕ) : ℕ := m*d^k
def nextTol (k d m : ℕ) := (tries k d m*k+1)*m

theorem frac_pos (hd : 0<d) : 0 < frac d := by unfold frac; positivity
theorem frac_nn (d : ℕ) : 0 ≤ frac d := by unfold frac; positivity

theorem frac_one (hd : 0<d) : frac d ≤ 1 := by
  rw [frac,div_le_iff₀ (by positivity : (0:ℚ)<d)]
  simpa using (Nat.one_le_cast.mpr hd : (1:ℚ)≤d)

theorem next_pos (k d : ℕ) (hm : 0<m) : 0 < nextTol k d m := by
  unfold nextTol
  positivity

theorem children_sum (k d : ℕ) (hm : 0<m) :
    (↑(tries k d m*k) : ℚ)*frac (nextTol k d m) ≤ frac m := by
  have ht : (0:ℚ) < m := by positivity
  have hr : (0:ℚ) < ↑(tries k d m*k)+1 := by positivity
  unfold frac nextTol
  rw [← mul_div_assoc,mul_one,Nat.cast_mul _ m,Nat.cast_add,Nat.cast_one]
  rw [div_le_div_iff₀ (mul_pos hr ht) ht]
  linarith only [ht]

theorem geometric (x : ℚ) (_h : 0 ≤ x) (hx : x ≤ 1) (n : ℕ) :
    (1-x)^n*(1+n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hx) _)
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [show 0 ≤ ((n:ℚ)+1)*x^2 by positivity]

omit [DecidableEq I] in
theorem prod_small {f : Finset I → ℚ} {a : ℚ} (hu : ∀ i ∈ F, f i ≤ a)
    (hl : ∀ i ∈ F, 0 ≤ f i) (ha : 0 ≤ a) :
    (∏ i ∈ F, f i) ≤ a ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    have hl' : ∀ j ∈ F, 0 ≤ f j := fun j hj => hl _ (mem_insert_of_mem hj)
    exact mul_le_mul (hu i (mem_insert_self ..))
      (ih (fun j hj => hu _ (mem_insert_of_mem hj)) hl') (prod_nonneg hl') ha

omit [DecidableEq I] in
theorem empty_miss (d : ℕ) : miss (fun _ : I => frac d) {∅} = 0 := by
  simp [miss,skip,cleared]

theorem miss_small (hd : 0<d) (hm : 0<m) (hb : bounded F k)
    (hn : tries k d m ≤ F.card) : miss (fun _ => frac d) F ≤ frac m := by
  let t := frac d^k
  have hp := frac_pos hd
  have h1 := frac_one hd
  have ht : 0 ≤ t := pow_nonneg hp.le _
  have htu : t ≤ 1 := pow_le_one₀ hp.le h1
  have h : miss (fun _ => frac d) F ≤ (1-t)^F.card := by
    refine prod_small ?_ (fun S _ => sub_nonneg.mpr
      (cleared_unit (w:=fun _ => frac d) (fun _ => ⟨hp.le,h1⟩) S).2) (sub_nonneg.mpr htu)
    intro S hs
    unfold skip cleared
    rw [prod_const]
    exact sub_le_sub_left (pow_le_pow_of_le_one hp.le h1 (hb _ hs)) _
  have h2 : (m:ℚ) ≤ 1+F.card*t := by
    have he : (↑(tries k d m):ℚ)*t = m := by
      unfold t tries frac
      simp only [Nat.cast_mul,Nat.cast_pow,div_pow,one_pow]
      field_simp
    calc
      _ = (↑(tries k d m):ℚ)*t := he.symm
      _ ≤ F.card*t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht
      _ ≤ 1+F.card*t := by linarith
  apply h.trans
  rw [frac,le_div_iff₀ (by positivity : (0:ℚ)<m)]
  exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr htu) _)).trans
    (geometric _ ht htu _)

end Tickets
