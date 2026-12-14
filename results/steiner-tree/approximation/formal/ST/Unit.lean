import ST.Linear
/-! Elementary identities shared between local pricing and the tail.
All reciprocal differences here are rational, including in the tail. -/
namespace ST.Local

theorem hm_step (n : ℕ) : hm (n+1) = hm n + inv (n+1) := by
  rw [hm,inv,Nat.cast_add,Nat.cast_one]

theorem inv_le {n m : ℕ} (hn : 1≤n) (h : n≤m) : inv m ≤ inv n := by
  unfold inv
  exact one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast h)

theorem inv_pos {n : ℕ} (hn : 0<n) : 0 < inv n := by
  unfold inv;positivity

theorem inv_nn (n : ℕ) : 0 ≤ inv n := by
  unfold inv;positivity

theorem gap_next (n : ℕ) : gap (n+1) = inv n - inv (n+1) := by rw [gap]; rfl

theorem gap_form {n : ℕ} (hn : 1≤n) : gap (n+1) = 1 / ((n:ℚ)*((n:ℚ)+1)) := by
  have h : 0 < (n:ℚ) := by exact_mod_cast hn
  simp only [gap_next,inv,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem gap_nn {n : ℕ} (hn : 2≤n) : 0 ≤ gap n := by
  rw [gap];exact sub_nonneg.mpr (inv_le (by omega) (by omega))

theorem gap_le {n m : ℕ} (hn : 2≤n) (h : n≤m) : gap m ≤ gap n := by
  obtain _|n := n
  · omega
  obtain _|m := m
  · omega
  rw [gap_form (by omega),gap_form (by omega)]
  have hn' : 0 < (n:ℚ) := by exact_mod_cast (show 0<n by omega)
  have e : (n:ℚ) ≤ m := by exact_mod_cast (show n≤m by omega)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul e (by linarith) (by linarith) (by linarith))

theorem tax_rec (d n : ℕ) (h : 3≤n) :
    tax d (n+1) = ((n-1:ℕ):ℚ) / (↑(d+(n-1):ℕ) : ℚ) * (tax d n + gap (n+1)) := by
  rw [tax,ite_eq_right (by omega)]

theorem tax_nn (d n : ℕ) : 0 ≤ tax d n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [tax]
    split
    · exact le_rfl
    exact mul_nonneg (by positivity) (add_nonneg ih (gap_nn (by omega)))

theorem tax_step_le (d n : ℕ) (hn : 3≤n) :
    tax d (n+1) ≤ tax d n + gap (n+1) := by
  rw [tax_rec d n hn]
  refine mul_le_of_le_one_left (add_nonneg (tax_nn ..) (gap_nn (by omega))) ?_
  exact (div_le_one (by exact_mod_cast (show 0 < d+(n-1) by omega) :
    (0:ℚ) < ↑(d+(n-1)))).mpr (by exact_mod_cast (show n-1 ≤ d+(n-1) by omega))

theorem inv_change {n k : ℕ} (hn : 12≤n) :
    inv n - inv (n+k) ≤ k * (1/156:ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a : gap (n+k+1) ≤ 1/156 := (gap_le (n:=13) (by decide) (by omega)).trans
      (by norm_num [gap,inv])
    rw [gap_next] at a
    rw [← Nat.add_assoc,Nat.cast_succ];linarith

theorem gap_tiny {n : ℕ} (h : 12≤n) : gap n ≤ 2/156 := by
  apply (gap_le (n:=12) (by decide) h).trans
  norm_num [gap,inv]

theorem hm_inc_le {n : ℕ} (h : 12≤n) (k : ℕ) :
    hm (n+1+k) - hm (n+1-1) ≤ hm (n+k) - hm (n-1) := by
  have t := inv_le (n:=n) (m:=n+k+1) (by omega) (by omega)
  rw [show n+1+k=n+k+1 by omega,hm_step,show n+1-1 = n-1+1 by omega,hm_step (n-1),
    show n-1+1=n by omega]
  linarith

theorem mean_inc {n k : ℕ} (h : 12≤n) (hk : k≤3) : mean k n ≤ mean k (n+1) + 2/156 := by
  have m := inv_change (k:=k) (show 12≤n+1 by omega)
  have g : inv n - inv (n+1) ≤ 1/156 := by
    simpa using inv_change (k:=1) h
  have kk : (k:ℚ) ≤ 3 := by exact_mod_cast hk
  rw [mean,mean,ite_eq_right (by omega : n≠1),ite_eq_right (by omega : n+1≠1),
    hm_step n,show n+1+k=n+k+1 by omega,hm_step]
  rw [show n+1+k=n+k+1 by omega] at m
  linarith
end ST.Local
