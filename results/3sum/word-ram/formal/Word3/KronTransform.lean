import Word3.KronPhase

/-!
One exact integer mode transform. The code has no depth argument. It computes
the length from register zero and explicitly copies each rotated sweep back.
The cap on signed data grows by R*H per sweep, without assuming positivity of
the input bound. Index temporaries are separately limited by the address bound.
-/

namespace Word3.Kron

open Word3.Ram

variable {I m : Store} {s w r R H V a b ptr d : ℕ} {M : Mat R} {x : Vec R d}

def clock (R d : ℕ) := 109+39*d + (d*phaseCost R (R^d)+3) + 1

theorem clock_bound (hR : 0 < R) (d : ℕ) :
    clock R d ≤ transformFactor R * (d+1) * R^d := by
  let N := R^d
  have hN : 1 ≤ N := Nat.one_le_pow _ _ hR
  have hP : N/R ≤ N := Nat.div_le_self _ _
  have h₀ : 113 ≤ transformFactor R * N := by
    have h := Nat.mul_le_mul_left (transformFactor R) hN
    rw [Nat.mul_one] at h
    unfold transformFactor at *
    omega
  have h₁ : 39 + phaseCost R N ≤ transformFactor R * N := by
    have h := Nat.mul_le_mul_right (rowsCost R+57) hP
    rw [Nat.mul_add N, Nat.mul_comm N (rowsCost R)] at h
    rw [phaseCost, transformFactor, Nat.add_mul]
    omega
  have hh := Nat.add_le_add h₀ (Nat.mul_le_mul_left d h₁)
  rw [show clock R d = 113 + d*(39+phaseCost R N) by unfold clock N; ring,
    show transformFactor R*(d+1)*R^d = transformFactor R*N+d*(transformFactor R*N)
      by unfold N; ring]
  exact hh

theorem transform_exact (hR : 1 < R) (hptr : ptr < 4)
    (hsw : s ≤ w) (hrw : R ≤ w) (hhw : H ≤ w) (hM : CoeffBound M H)
    (ha : Segment s a (R^d)) (hb : Segment s b (R^d)) (hsep : Separate a b (R^d))
    (hd : m 0 = (d : ℤ)) (hpa : m ptr = (a : ℤ)) (hpb : m 3 = (b : ℤ))
    (hx : Placed m a x) (hv : Bounded x V) (hw : V * growth R H d ≤ w) :
    ∃ n, Run I r s w (transform ptr M) m n (clock R d) ∧
      Placed n a (action M x) ∧ Bounded (action M x) (V * growth R H d) ∧
      Registers R (R^d) n ∧ PairFrame 4 a b (R^d) m n := by
  have hN : R^d ≤ w := (Nat.le_add_left _ _).trans (ha.2.trans hsw)
  obtain ⟨y, hsetup, hreg, hy₇, hf⟩ := setup_run (I := I) (r := r)
    ha.capacity hR hrw hN hd
  have hy : Placed y a x := hx.move fun _ _ => hf.high (ha.upper _)
  have hc : Capped y a (R^d) (V * growth R H 0) := by
    simpa [growth] using Placed.cap (by omega : 0 < R) hy hv
  obtain ⟨n, hloop, hstage, hcap, hreg', hg⟩ := phase_loop (I := I) (r := r)
    hR hptr hsw hhw hM ha hb hsep ((hf.low hptr).trans hpa)
    ((hf.low (by decide : 3 < 4)).trans hpb) hreg hy₇ rfl hc (V := V) hw
    (stage_start _ _ _ _)
  have hvec : (fun z : Index R d => y (a+offset z)) = x := funext hy
  have hp := stage_end hstage
  rw [hvec] at hp
  exact ⟨n, .seq hsetup hloop, hp, hp.bound hcap, hreg',
    fun i hi hoa hob => (hg _ (by omega) hoa hob).trans (hf i hi)⟩

theorem transform_run (hR : 1 < R) (hptr : ptr < 4)
    (hsw : s ≤ w) (hrw : R ≤ w) (hhw : H ≤ w) (hM : CoeffBound M H)
    (ha : Segment s a (R^d)) (hb : Segment s b (R^d)) (hsep : Separate a b (R^d))
    (hd : m 0 = (d : ℤ)) (hpa : m ptr = (a : ℤ)) (hpb : m 3 = (b : ℤ))
    (hx : Placed m a x) (hv : Bounded x V) (hw : V * growth R H d ≤ w) :
    ∃ n t, Run I r s w (transform ptr M) m n t ∧
      t ≤ transformFactor R * (d+1) * R^d ∧
      Placed n a (action M x) ∧ Bounded (action M x) (V * growth R H d) ∧
      Registers R (R^d) n ∧ PairFrame 4 a b (R^d) m n := by
  obtain ⟨n, hr, h⟩ := transform_exact (I := I) (r := r)
    hR hptr hsw hrw hhw hM ha hb hsep hd hpa hpb hx hv hw
  exact ⟨n, _, hr, clock_bound (by omega) d, h⟩

end Word3.Kron
