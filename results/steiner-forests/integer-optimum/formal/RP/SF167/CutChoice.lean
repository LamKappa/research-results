import RP.SF167.TrafficBill
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}


def baseRank : ℕ := 1000000000000
def rounds : ℕ := Classical.choose (show ∃ n : ℕ, n=2000000000000 from
  ⟨2000000000000,rfl⟩)
theorem rounds_eq : rounds=2000000000000 :=
  Classical.choose_spec (show ∃ n : ℕ, n=2000000000000 from ⟨2000000000000,rfl⟩)
def threshold (i : ℕ) := baseRank*2^i
def charge (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) (m : ℕ) :=
  ∑ r ∈ T, if m < count g P F r J then (m:ℚ)*r.len else 0
def endBill (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (m : Finset V → ℕ) :=
  ∑ J, charge g P F T J (m J)

theorem threshold_mono : Monotone threshold :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem sum_below (n m : ℕ) :
    (∑ i ∈ range n, if threshold i < m then threshold i else 0) ≤ 2*m ∧
    (∑ i ∈ range n, if threshold i < m then threshold i else 0) ≤ threshold n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : threshold (n+1) = 2 * threshold n := by
      rw [threshold,threshold,pow_succ]; ring
    rw [sum_range_succ,h]
    split <;> omega

theorem charge_avg (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (n : ℕ) :
    (∑ i ∈ range n, charge g P F T J (threshold i)) ≤ 2*load g P F T J := by
  unfold charge load
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro r _
  have hs : (∑ i ∈ range n, if threshold i < count g P F r J then (threshold i:ℚ) else 0)
      ≤ 2*(count g P F r J:ℚ) := by
    exact_mod_cast (sum_below n (count g P F r J)).1
  simpa only [sum_mul,ite_mul,zero_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right hs r.pos.le

theorem charge_choice (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :
    ∃ m, baseRank ≤ m ∧ m ≤ threshold rounds ∧
      charge g P F T J m ≤ 1*ε*load g P F T J := by
  have h0 : 0 < rounds := by rw [rounds_eq]; decide
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range rounds)
    (fun i => charge g P F T J (threshold i)) (nonempty_range_iff.mpr h0.ne')
  have hh := (sum_le_sum hmin).trans (charge_avg g P F T J rounds)
  rw [sum_const,nsmul_eq_mul,card_range] at hh
  have h1 : (rounds:ℚ) = 2000000000000 := by rw [rounds_eq]; norm_num
  rw [h1] at hh
  refine ⟨threshold i,?_,threshold_mono (mem_range.mp hi).le,?_⟩
  · exact (show baseRank = threshold 0 by simp [threshold]).trans_le
      (threshold_mono (Nat.zero_le _))
  · unfold ε
    linarith only [hh]

include hc
theorem choose_cutoffs (hf : g.Minimal P F) (hh : g.Progress P g.cost h) :
    ∃ m : Finset V → ℕ, (∀ J, baseRank ≤ m J ∧ m J ≤ threshold rounds) ∧
      endBill g P F T m ≤ 1*ε*g.bill F := by
  choose m h1 h2 h3 using charge_choice g P F T
  refine ⟨m,fun J => ⟨h1 J,h2 J⟩,?_⟩
  have he := sum_le_sum (s:=univ) (fun J _ => h3 J)
  rw [← mul_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_left (total_load hc hf hh)
    (by norm_num [ε]))

omit hc in
theorem endBill_nn (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (m : Finset V → ℕ) : 0 ≤ endBill g P F T m := by
  apply sum_nonneg
  intro J _
  apply sum_nonneg
  intro r _
  split
  · exact mul_nonneg (Nat.cast_nonneg _) r.pos.le
  · exact le_rfl

end Era
end
end R67
