import Word3.StreamLabels

/-! Any prefix of the prescribed tail fits the same rank and space envelopes. -/

namespace Word3.Stream.Rates
open Word3.Transform Word3.Wiring

variable {κ p m k v n i j a b c o e : ℕ} [Fact p.Prime]

theorem partial_word (cfg : Scale.Settings κ p m k)
    (hv : Scale.Fits (Scale.unit m k) n (Scale.root m k v)) (he : e ≤ Scale.tail p m k v) :
    width p ^ e ≤ (n+2)^1 := by
  have hw : 0 < width p := (NeZero.pos p).trans_le (width_lt p).1
  exact (Nat.pow_le_pow_right hw he).trans (freq_word cfg hv)

theorem partial_steps (cfg : Scale.Settings κ p m k) (he : e ≤ Scale.tail p m k v) (C : ℕ) :
    C*((v+e+1)*(width p^e*Rad p (25*m) k ^ v)) ≤ (3*C)*Scale.root m k v ^ 26606429 := by
  have hroot : 0 < Scale.root m k v := Nat.pow_pos (Nat.pow_pos (by decide))
  have hbase : 1 < Scale.unit m k :=
    Nat.one_lt_pow (Nat.mul_ne_zero cfg.mpos.ne' cfg.chosen.ne') (by decide)
  have hd : v ≤ Scale.root m k v := Kron.fit_depth hbase v
  have htail : e ≤ Scale.root m k v :=
    he.trans (Nat.lt_two_pow_self.le.trans (cfg.systems v).2.1)
  have hw : 0 < width p := (NeZero.pos p).trans_le (width_lt p).1
  have hfreq : width p^e ≤ Freq p m k v := Nat.pow_le_pow_right hw he
  have hvol := (Nat.mul_le_mul_right (Rad p (25*m) k ^ v) hfreq).trans (time_volume cfg v)
  have htot := Nat.mul_le_mul (by omega : v+e+1 ≤ 3*Scale.root m k v) hvol
  apply (Nat.mul_le_mul_left C htot).trans
  rw [show 26606429 = 26606428+1 by decide,Nat.pow_succ']
  ring_nf
  exact le_rfl

theorem partial_space (cfg : Scale.Settings κ p m k) (he : e ≤ Scale.tail p m k v)
    (T : Pipeline i j a b c o (Rad p (25*m) k) p (width p))
    (ha : a ≤ Limit p m k) (hb : b ≤ Limit p m k) (hc : c ≤ Limit p m k) :
    pipelineSpace i j a b c o (Rad p (25*m) k) v p (width p) e ≤
      115 * Scale.root m k v ^ 26473611 := by
  apply le_trans _ (space_volume cfg T ha hb hc v)
  have hw : 0 < width p := (NeZero.pos p).trans_le (width_lt p).1
  have hz := Nat.pow_le_pow_right hw he
  have hy := Nat.pow_le_pow_right (NeZero.pos p) he
  unfold pipelineSpace
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le_max le_rfl hz)) _
    · exact Nat.mul_le_mul_right _ hy
  · exact Nat.mul_le_mul_right _ hz

end Word3.Stream.Rates
