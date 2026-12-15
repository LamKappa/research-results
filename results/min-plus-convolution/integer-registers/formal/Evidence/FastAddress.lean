import Evidence.FastGeneration

namespace Evidence.Fast
open Net

/-- All chirp exponents, including every index of the zero-padded
kernel, require at most twice the declared ordinary width. -/
theorem phase_slots (s p : ℕ) {a : ℕ} (ha : a < len s) :
    (tri a).log2+1 ≤ 2*slots s p := by
  apply (phase_bits ha (show 1≤exponent s by unfold exponent; omega)).trans
  unfold exponent slots
  omega

/-- This controls the total charge, hence also the number of numbered
writes. Only the contents of wide payload cells can exceed it in bits. -/
theorem fee_fits (s p : ℕ) : fee s p < 2^(32*slots s p) := by
  have hs : s+1 ≤ 2^(s.log2+1) := Nat.lt_log2_self
  have hw : (s.log2+3)^16 ≤ (2^(s.log2+3))^16 :=
    Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hk : (slots s p)^6 ≤ (2^slots s p)^6 :=
    Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  unfold fee sizeBound
  apply lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul (show 10000≤2^14 by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul (show 200000≤2^18 by decide) hs) hw)) hk)
  rw [← pow_mul, ← pow_mul]
  simp only [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold slots
  omega

variable {p : ℕ} {A B : Type}

/-- Largest individual allocated bank, including the banks of copies
and all tables of the fixed preprocessing phase. -/
def largest : {A B : Type} → Net p A B → ℕ
  | _, _, @Net.row _ _ _ _ a _ _ => a.width
  | _, _, .seq f g => max (largest f) (largest g)
  | _, _, @Net.copies _ _ _ _ _ a f =>
    max a.width (Finset.univ.sup fun i => largest (f i))
  | _, _, .prep f z g => max (largest f) (largest (g (f.short z)))

theorem bank_events (f : Net p A B) : largest f ≤ events f := by
  induction f with
  | @row X Y _ a k g =>
    rw [largest,events,Bank.width_eq]
    have u := Finset.sum_le_sum (s:=Finset.univ) (fun i : Y => fun _ =>
      Nat.le_add_right 1 (∑ j : Fin k, (4+scaleSteps (p.log2+1) (g i j).2.val)))
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at u
    exact u.trans (Nat.le_add_left _ _)
  | seq f g i j => rw [events,largest]; omega
  | prep f z g i j =>
    have := j (f.short z)
    rw [events,largest]
    omega
  | copies f ih =>
    rw [events,largest,Bank.width_eq]
    refine max_le (by omega) (Finset.sup_le ?_)
    intro i hi
    exact (ih i).trans ((Finset.single_le_sum
      (f:=fun t => events (f t)) (fun t _ => Nat.zero_le _) hi).trans
        (Nat.le_add_left _ _))

theorem address_bits {s : ℕ} [NeZero p] (hs : 0<s) (ξ : ZMod p) :
    largest (plan s ξ) < 2^(32*slots s p) := by
  have h := generation hs ξ (fun _ => 0) (fun _ => 0)
  have he : events (plan s ξ) ≤
      (events (plan s ξ)+3+10*(s+1)+10*len s)*64*(slots s p)^5 := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold slots; positivity))
    omega
  exact ((bank_events _).trans (he.trans (h.1.trans h.2.2.1))).trans_lt (fee_fits _ _)

end Evidence.Fast
