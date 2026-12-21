import Word3.KronPhysical

/-!
Audit of every sweep in an actual successful call. Signed data and partial
sums have a data-dependent bound even when the caller's word width is much
larger. Radix literals, coefficient literals and addresses have the separate
bounds in the physical statement. Zero inputs need not dominate those literals.
-/

namespace Word3.Kron

open Word3.Ram

variable {I m n : Store} {s w r R H V a b P ptr N k t d l : ℕ} {M : Mat R}

/-- Data read by the dot code, all scalar products, and every (possibly
    empty) prefix of each accumulation. The list bound is stronger than
    the prefix property, since it allows repeated column numbers too. -/
def Arithmetic (M : Mat R) (m : Store) (a P V U : ℕ) : Prop :=
  ∀ q < P, ∀ i : Fin R,
    (∀ j : Fin R, (m (a+q*R+j.val)).natAbs ≤ V ∧
      (M i j * m (a+q*R+j.val)).natAbs ≤ U) ∧
    (∀ js : List (Fin R), js.length ≤ R →
      ((js.map fun j => M i j * m (a+q*R+j.val)).sum).natAbs ≤ U)

theorem arithmetic_of_cap (hR : 0 < R) (hm : CoeffBound M H)
    (hc : Capped m a (R*P) V) : Arithmetic M m a P V (R*H*V) := by
  intro q hq i
  have hblock := block_cap hc hq
  constructor
  · intro j
    refine ⟨hblock _ j.isLt, ?_⟩
    rw [Int.natAbs_mul, Nat.mul_assoc]
    have h : H*V ≤ R*(H*V) := by simpa using Nat.mul_le_mul_right (H*V) hR
    exact (Nat.mul_le_mul (hm.2 i j) (hblock _ j.isLt)).trans h
  · intro js hj
    rw [Nat.mul_assoc]
    exact (prefix_bound hm hblock i js).trans (Nat.mul_le_mul_right _ hj)

/-- A record of the actual chronological states of the main loop. -/
inductive Sweeps (I : Store) (r s w ptr : ℕ) (M : Mat R) (a d H V : ℕ) :
    ℕ → ℕ → Store → Store → ℕ → Prop
  | stop {m : Store} (slot : 7 < s) (done : m 7 = 0)
      (last : Capped m a (R^d) (V*growth R H d)) :
      Sweeps I r s w ptr M a d H V 0 d m m 3
  | next {m x n : Store} {k t u v : ℕ}
      (slot : 7 < s) (count : m 7 = (↑(k+1 : ℕ))) (depth : k+1+t = d)
      (before : Capped m a (R^d) (V*growth R H t))
      (math : Arithmetic M m a (R^d/R) (V*growth R H t) (V*growth R H (t+1)))
      (step : Run I r s w (phase ptr M) m x u)
      (read : Rotated M (R^d/R) m a x a)
      (after : Capped x a (R^d) (V*growth R H (t+1)))
      (tail : Sweeps I r s w ptr M a d H V k (t+1) x n v) :
      Sweeps I r s w ptr M a d H V (k+1) t m n (u+v+4)

theorem Sweeps.run (h : Sweeps I r s w ptr M a d H V k t m n l) :
    Run I r s w (.loop 7 (phase ptr M)) m n l := by
  induction h with
  | stop hslot hzero _ => exact .stop hslot hzero
  | next hslot hcount _ _ _ hstep _ _ _ ih => exact .next hslot (by omega) hstep ih

theorem sweep_history (hR : 1 < R) (hptr : ptr < 4)
    (hsw : s ≤ w) (hH : H ≤ w) (hM : CoeffBound M H)
    (ha : Segment s a (R^d)) (hb : Segment s b (R^d)) (hsep : Separate a b (R^d))
    (hpa : m ptr = (a : ℤ)) (hpb : m 3 = (b : ℤ)) (hreg : Registers R (R^d) m)
    (hk : m 7 = (k : ℤ)) (hd : k+t = d)
    (hcap : Capped m a (R^d) (V * growth R H t))
    (hw : V * growth R H d ≤ w)
    (hrun : Run I r s w (.loop 7 (phase ptr M)) m n l) :
    Sweeps I r s w ptr M a d H V k t m n l := by
  have hs := ha.capacity
  have hN : R^d ≤ w := (Nat.le_add_left _ _).trans (ha.2.trans hsw)
  have hR' : 0 < R := by omega
  have hdim := (fit_depth hR d).trans hN
  induction k generalizing m t l with
  | zero =>
    rw [Nat.zero_add] at hd
    subst t
    cases hrun with
    | stop hslot hz => exact .stop hslot hz hcap
    | next _ hne _ _ => exact False.elim (hne hk)
  | succ k ih =>
    cases hrun with
    | stop _ hz => omega
    | next hslot _ hx htail =>
      let P := R^(k+t)
      have he : R^d = R*P := by rw [show d = k+t+1 by omega, Nat.pow_succ']
      have hP : R^d/R = P := by rw [he, Nat.mul_div_cancel_left _ hR']
      have h₀ : V * growth R H t ≤ w :=
        (Nat.mul_le_mul_left _ (growth_mono hR' hM.1 (by omega : t ≤ d))).trans hw
      have hnext : R*H*(V * growth R H t) = V * growth R H (t+1) := by
        unfold growth; rw [pow_succ]; ring
      have h₁ : R*H*(V * growth R H t) ≤ w := by
        rw [hnext]
        exact (Nat.mul_le_mul_left _ (growth_mono hR' hM.1 (by omega : t+1 ≤ d))).trans hw
      have g : Grid M s w a b P H (V*growth R H t) :=
        ⟨by rwa [← he], by rwa [← he], by rwa [← he], hM, hsw, hH, h₀, h₁⟩
      obtain ⟨z, hz, hr, hc, h₇, hreg', hf⟩ := phase_run (I := I) (r := r) g hR' hptr hpa hpb
        (by rwa [← he]) (k := k) hk (by omega) (by rwa [← he])
      have hxz := (hx.unique hz).1
      subst z
      rw [← he, hnext] at hc
      rw [← he] at hreg' hf
      have hlo : 7 ≤ a := le_trans (by decide : 7 ≤ 16) ha.1
      have hlo' : 7 ≤ b := le_trans (by decide : 7 ≤ 16) hb.1
      refine .next hslot hk hd hcap ?_ hx (by rwa [hP]) hc ?_
      · rw [hP, ← hnext]
        exact arithmetic_of_cap hR' hM (by rwa [← he])
      · exact ih ((hf.low hlo hlo' (by omega : ptr < 7)).trans hpa)
          ((hf.low hlo hlo' (by decide : 3 < 7)).trans hpb) hreg' h₇ (by omega) hc htail

/-- Applicable to any execution of the fixed code, including calls inside
    batch. The loop certificate explicitly includes the same Run transitions. -/
theorem transform_history {x : Vec R d} (hR : 1 < R) (hptr : ptr < 4)
    (hsw : s ≤ w) (hrw : R ≤ w) (hhw : H ≤ w) (hM : CoeffBound M H)
    (ha : Segment s a (R^d)) (hb : Segment s b (R^d)) (hsep : Separate a b (R^d))
    (hd : m 0 = (d : ℤ)) (hpa : m ptr = (a : ℤ)) (hpb : m 3 = (b : ℤ))
    (hx : Placed m a x) (hv : Bounded x V) (hw : V * growth R H d ≤ w)
    (hrun : Run I r s w (transform ptr M) m n l) :
    ∃ y l₀ l₁, Run I r s w (setup R) m y l₀ ∧
      Sweeps I r s w ptr M a d H V d 0 y n l₁ ∧ l = l₀+l₁+1 := by
  have hN : R^d ≤ w := (Nat.le_add_left _ _).trans (ha.2.trans hsw)
  unfold transform at hrun
  cases hrun with
  | seq hstart hrest =>
    obtain ⟨y, hy, hg, h₇, hf⟩ := setup_run (I := I) (r := r) ha.capacity hR hrw hN hd
    have he := (hstart.unique hy).1
    subst y
    have hc := (Placed.cap (by omega : 0 < R) hx hv).move (fun i _ => hf.high (ha.upper i))
    refine ⟨_, _, _, hstart, ?_, rfl⟩
    exact sweep_history hR hptr hsw hhw hM ha hb hsep ((hf.low hptr).trans hpa)
      ((hf.low (by decide : 3 < 4)).trans hpb) hg h₇ rfl
      (by simpa [growth] using hc) hw hrest

end Word3.Kron
