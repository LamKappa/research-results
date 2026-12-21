import Word3.KronPoint

/-! A full sweep, followed by an explicit copy back and a counter update. -/

namespace Word3.Kron

open Word3.Ram

variable {I m n z : Store} {s w r R H V a b P N ptr k lo d : ℕ} {M : Mat R}

def PairFrame (lo a b N : ℕ) (m n : Store) : Prop :=
  ∀ i, i < lo ∨ 16 ≤ i → Outside i a N → Outside i b N → n i = m i

theorem PairFrame.trans (hf : PairFrame lo a b N m n) (hg : PairFrame lo a b N n z) :
    PairFrame lo a b N m z := fun i hi ha hb =>
  (hg i hi ha hb).trans (hf i hi ha hb)

theorem PairFrame.low (hf : PairFrame lo a b N m n) (ha : lo ≤ a) (hb : lo ≤ b)
    {i : ℕ} (hi : i < lo) : n i = m i :=
  hf i (.inl hi) (.inl (by omega)) (.inl (by omega))

theorem phase_run (g : Grid M s w a b P H V)
    (hR : 0 < R) (hptr : ptr < 4)
    (ha : m ptr = (a : ℤ)) (hb : m 3 = (b : ℤ))
    (hreg : Registers R (R*P) m) (hk : m 7 = (↑(k+1 : ℕ))) (hw : k ≤ w)
    (hc : Capped m a (R*P) V) :
    ∃ n, Run I r s w (phase ptr M) m n (58+P*(rowsCost R+57)+(R*P)*90) ∧
      Rotated M P m a n a ∧ Capped n a (R*P) (R*H*V) ∧ n 7 = (k : ℤ) ∧
      Registers R (R*P) n ∧ PairFrame 7 a b (R*P) m n := by
  have h₈ : m 8 = (P : ℤ) := by rw [hreg.stride, Nat.mul_div_cancel_left _ hR]
  obtain ⟨x, h₁, hx, hcap, hf⟩ := sweep_run (I := I) (r := r) g hR hptr ha hb
    hreg.one hreg.radix h₈ hc
  have hlo : 9 ≤ b := le_trans (by decide : 9 ≤ 16) g.temp.1
  have hlo' : 9 ≤ a := le_trans (by decide : 9 ≤ 16) g.input.1
  obtain ⟨y, h₂, hy, hg⟩ := copyBack_run (I := I) (r := r) g.input g.temp g.sep g.addr hptr
    ((hf.low hlo (by omega : ptr < 9)).trans ha)
    ((hf.low hlo (by decide : 3 < 9)).trans hb)
    ((hf.low hlo (by decide : 4 < 9)).trans hreg.size)
    ((hf.low hlo (by decide : 5 < 9)).trans hreg.one) hcap g.productFit
  have hlow : ∀ i < 9, y i = m i := fun i hi => (hg.low hlo' hi).trans (hf.low hlo hi)
  let n := Ram.set y 7 (k : ℤ)
  have hs := g.input.capacity
  have h₃ : Run I r s w (.atom (.bin 7 .sub 7 5)) y n 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hlow _ (by decide), hlow _ (by decide), hk, hreg.one]; omega)
      (by rwa [Int.natAbs_natCast])
  have ht := Run.seq h₁ (Run.seq h₂ h₃)
  have he : ∀ i < R*P, n (a+i) = x (b+i) := fun i hi =>
    (set_ne _ _ (by omega : a+i ≠ 7)).trans (hy _ hi)
  rw [show 58+P*(rowsCost R+57)+(R*P)*90 =
    (20+P*(rowsCost R+57)) + ((20+R*P*90)+16+1)+1 by omega]
  refine ⟨n, ht, ?_, ?_, set_same _ _ _, hreg.move ?_, ?_⟩
  · exact fun i q hq => (he _ (block_lt i.isLt hq)).trans (hx i q hq)
  · exact fun i hi => by rw [he i hi]; exact hcap _ hi
  · exact fun i hi hj => (set_ne _ _ hj).trans (hlow i hi)
  · intro i hi hoa hob
    exact (set_ne _ _ (by omega : i ≠ 7)).trans
      ((hg i (by omega) hoa).trans (hf i (by omega) hob))

def phaseCost (R N : ℕ) := 62+(N/R)*(rowsCost R+57)+N*90

theorem growth_mono (hR : 0 < R) (hH : 1 ≤ H) {j : ℕ} (hj : j ≤ d) :
    growth R H j ≤ growth R H d := Nat.pow_le_pow_right (Nat.mul_pos hR hH) hj

theorem phase_loop {t : ℕ} {raw : ℕ → ℤ} (hR : 1 < R) (hptr : ptr < 4)
    (hsw : s ≤ w) (hH : H ≤ w) (hM : CoeffBound M H)
    (ha : Segment s a (R^d)) (hb : Segment s b (R^d)) (hsep : Separate a b (R^d))
    (hpa : m ptr = (a : ℤ)) (hpb : m 3 = (b : ℤ)) (hreg : Registers R (R^d) m)
    (hk : m 7 = (k : ℤ)) (hd : k+t = d)
    (hcap : Capped m a (R^d) (V * growth R H t))
    (hw : V * growth R H d ≤ w) (hstage : Stage M raw k t m a) :
    ∃ n, Run I r s w (.loop 7 (phase ptr M)) m n (k*phaseCost R (R^d)+3) ∧
      Stage M raw 0 d n a ∧ Capped n a (R^d) (V * growth R H d) ∧
      Registers R (R^d) n ∧ PairFrame 7 a b (R^d) m n := by
  have hs := ha.capacity
  have hN : R^d ≤ w := (Nat.le_add_left _ _).trans (ha.2.trans hsw)
  have hR' : 0 < R := by omega
  have hdim : d ≤ w := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hR _).trans hN)
  induction k generalizing m t with
  | zero =>
    rw [Nat.zero_add] at hd
    subst t
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨m, .stop (by omega) hk, hstage, hcap, hreg, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    let P := R^(k+t)
    have he : R^d = R*P := by rw [show d = k+t+1 by omega, Nat.pow_succ']
    have h₀ : V * growth R H t ≤ w :=
      (Nat.mul_le_mul_left _ (growth_mono hR' hM.1 (by omega : t ≤ d))).trans hw
    have hnext : R*H*(V * growth R H t) = V * growth R H (t+1) := by
      unfold growth; rw [pow_succ]; ring
    have h₁ : R*H*(V * growth R H t) ≤ w := by
      rw [hnext]
      exact (Nat.mul_le_mul_left _ (growth_mono hR' hM.1 (by omega : t+1 ≤ d))).trans hw
    have g : Grid M s w a b P H (V*growth R H t) :=
      ⟨by rwa [← he], by rwa [← he], by rwa [← he], hM, hsw, hH, h₀, h₁⟩
    obtain ⟨x, hrun, hr, hc, hx, hreg', hf⟩ := phase_run (I := I) (r := r)
      g hR' hptr hpa hpb (by rwa [← he]) (k := k) hk (by omega) (by rwa [← he])
    rw [← he, hnext] at hc
    rw [← he] at hreg' hf
    have hlo : 7 ≤ a := le_trans (by decide : 7 ≤ 16) ha.1
    have hlo' : 7 ≤ b := le_trans (by decide : 7 ≤ 16) hb.1
    obtain ⟨n, hrest, hstage', hcap', hreg'', hg⟩ := ih
      ((hf.low hlo hlo' (by omega : ptr < 7)).trans hpa)
      ((hf.low hlo hlo' (by decide : 3 < 7)).trans hpb) hreg' hx (t := t+1) (by omega)
      hc (stage_next hstage hr)
    have ht := Run.next (by omega : 7 < s) (by omega : m 7 ≠ 0) hrun hrest
    have hprice : phaseCost R (R^d) = 62+P*(rowsCost R+57)+(R*P)*90 := by
      rw [phaseCost, he, Nat.mul_div_cancel_left _ hR']
    rw [Nat.succ_mul,
      show k*phaseCost R (R^d) + phaseCost R (R^d) + 3 =
        (58+P*(rowsCost R+57)+(R*P)*90) + (k*phaseCost R (R^d)+3) + 4 by omega]
    exact ⟨n, ht, hstage', hcap', hreg'', hf.trans hg⟩

end Word3.Kron
