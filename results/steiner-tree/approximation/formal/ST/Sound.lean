import ST.Digits
/-! Soundness of every node of a certificate. No reference to any
particular set of multipliers or linear inequalities is needed here. -/
namespace ST.Kernel

def Enabled (d : Data) (a : ℕ) (x : ℕ → ℝ) :=
  ∀ j, a.testBit j → Bound x 1 (d.bank j)

def Actions (d : Data) (x : ℕ → ℝ) :=
  ∀ i < 128,
    Bound x 1 (d.bank (31+i*6)) ∨
    Bound x 1 (d.bank (31+i*6+1)) ∨
    Bound x 1 (d.bank (31+i*6+2)) ∨
    Bound x 1 (d.bank (31+i*6+3)) ∨
    (Bound x 1 (d.bank (31+i*6+4)) ∧ Bound x 1 (d.bank (31+i*6+5)))

def Safe (d : Data) : Prop :=
  (∀ i ≤ 48, scale*(2*bias) + digit d.offset i < radix) ∧
  (∀ i < 48, d.mask.testBit (91 + 92*(i+1)))

def Conclusion (d : Data) (x : ℕ → ℝ) : Prop :=
  (∑ i ∈ Finset.range 48,
    ((high : ℝ) - (scale:ℝ)*bias - (digit d.offset (i+1) : ℝ))*x i) ≤ 0

variable {d : Data} {a : ℕ} {x : ℕ → ℝ}

theorem Enabled.total_bound (h : Enabled d a x) (fuel : ℕ) (k : fuel ≤ 18) (z : ℕ) :
    ∃ m, m ≤ fuel * width ∧ Bound x m (total d.bank a fuel z) := by
  induction fuel generalizing z with
  | zero => exact ⟨0, Nat.zero_le _,nil_bound x⟩
  | succ n ih =>
    rw [total]
    split
    · exact ⟨0,Nat.zero_le _, nil_bound x⟩
    · dsimp only
      obtain ⟨m,hm,bm⟩ := ih (by omega) (z/stride)
      have cap := Nat.mul_le_mul_right width k
      have step := Nat.le_of_lt (Nat.mod_lt (z/1024) (by decide : 0 < width))
      rw [Nat.succ_mul] at cap ⊢
      split
      · rename_i hx
        exact ⟨_,by exact add_le_add step hm |>.trans_eq (Nat.add_comm ..),
          ((h _ hx).mul step).add bm (by omega)⟩
      · rw [zero_add]
        exact ⟨m,by omega,bm⟩

theorem passed (s : Safe d) (nn : ∀ i < 48, 0 ≤ x i) (h : Enabled d a x)
    {z : ℕ} (ok : passes d a z) : Conclusion d x := by
  let t := total d.bank a 18 z
  have q : t % radix = scale ∧ (t+d.offset) &&& d.mask = d.mask := by
    simpa only [passes, Bool.and_eq_true,beq_iff_eq,t] using ok
  obtain ⟨m,_,hm⟩ := h.total_bound 18 le_rfl z
  have ms : m = scale := by rw [←hm.tag,digit_zero]; exact q.1
  rw [ms] at hm
  have amount_le : amount x t ≤ (scale:ℝ)*bias*sumInput x := hm.pay
  have lower (i) (hi : i < 48) :
      (high:ℝ) - (digit d.offset (i+1) : ℝ) ≤ (digit t (i+1) : ℝ) := by
    have eq : digit (t+d.offset) (i+1) = digit t (i+1) + digit d.offset (i+1) :=
      digit_add fun j hj => lt_of_le_of_lt
        (Nat.add_le_add_right (hm.le j (by omega)) _) (s.1 j (by omega))
    have pr := detected _ _ _ (s.2 i hi) q.2
    rw [eq] at pr
    exact sub_le_iff_le_add.mpr (by exact_mod_cast pr)
  unfold Conclusion
  refine le_trans ?_ (sub_nonpos.mpr amount_le)
  rw [amount,sumInput,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (nn i (Finset.mem_range.mp hi))
  linarith [lower i (Finset.mem_range.mp hi)]

theorem Enabled.one (h : Enabled d a x) {i k : ℕ} (hk : k ≠ 4)
    (b : Bound x 1 (d.bank (31+i*6+k))) : Enabled d (enable a i k) x := by
  intro j hj
  rw [enable,ite_eq_right hk,Nat.testBit_or,Bool.or_eq_true] at hj
  rcases hj with p|p
  · exact h j p
  rw [show (1:ℕ) = 2^0 by decide, Nat.testBit_shiftLeft, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at p
  exact (show 31+i*6+k=j by omega) ▸ b

theorem Enabled.two (h : Enabled d a x) {i : ℕ}
    (b : Bound x 1 (d.bank (31+i*6+4))) (c : Bound x 1 (d.bank (31+i*6+5))) :
    Enabled d (enable a i 4) x := by
  intro j hj
  rw [enable,ite_eq_left rfl,Nat.testBit_or,Bool.or_eq_true] at hj
  rcases hj with p|p
  · exact h j p
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq] at p
  have t : j-(31+i*6+4) < 2 := by
    by_contra! l
    have e : (3:ℕ) < 2^(j-(31+i*6+4)) :=
      lt_of_lt_of_le (by decide : 3 < (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) l)
    have eq := Nat.testBit_lt_two_pow e
    exact Bool.noConfusion (p.2.symm.trans eq)
  rcases (show j = 31+i*6+4 ∨ j = 31+i*6+5 by omega) with rfl|rfl
  · exact b
  exact c

theorem accept_sound (s : Safe d) (nn : ∀ i < 48, 0 ≤ x i)
    (all : Actions d x) (h : Enabled d a x)
    (c : Check) (ok : accepted d a c) : Conclusion d x := by
  induction c generalizing a with
  | done z => exact passed s nn h ok
  | split i u v y w z f g j p q =>
    simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨hi,hu⟩,hv⟩,hy⟩,hw⟩,hz⟩ := ok
    rcases all i hi with b | b | b | b | ⟨b,c⟩
    · exact f (h.one (by decide : 0 ≠ 4) b) hu
    · exact g (h.one (by decide : 1 ≠ 4) b) hv
    · exact j (h.one (by decide : 2 ≠ 4) b) hy
    · exact p (h.one (by decide : 3 ≠ 4) b) hw
    exact q (h.two b c) hz

theorem sound (cert : Certifies d start) (s : Safe d) (nn : ∀ i < 48, 0 ≤ x i)
    (all : Actions d x) (h : Enabled d start x) : Conclusion d x := by
  obtain ⟨p,ok⟩ := cert
  exact accept_sound s nn all h p ok
end ST.Kernel
