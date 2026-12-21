import Word3.KronTransform

/-!
Two different forward transforms, in-place Hadamard multiplication and
an output transform. No invertibility of C is needed. The two source
buffers and a single scratch buffer may be placed in any order.
-/

namespace Word3.Kron

open Word3.Ram

variable {I m n : Store} {s w r R d a b c X Y HA HB HC : ℕ}
    {A B C : Mat R} {x y : Vec R d}

/-- A common word bound for controls, the two transformed inputs, and all
    intermediate sums on the output side. Zero input bounds are permitted. -/
structure Caps (w R d X Y HA HB HC : ℕ) : Prop where
  radix : R ≤ w
  leftCoeff : HA ≤ w
  rightCoeff : HB ≤ w
  outputCoeff : HC ≤ w
  left : X * growth R HA d ≤ w
  right : Y * growth R HB d ≤ w
  result : (X * growth R HA d) * (Y * growth R HB d) * growth R HC d ≤ w

theorem Controls.move (h : Controls m d a b c) (hf : ∀ i < 4, n i = m i) :
    Controls n d a b c := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  exact ⟨(hf _ (by decide)).trans h₀, (hf _ (by decide)).trans h₁,
    (hf _ (by decide)).trans h₂, (hf _ (by decide)).trans h₃⟩

theorem Segment.lo {N : ℕ} (hs : Segment s a N) : 4 ≤ a :=
  le_trans (by decide : 4 ≤ 16) hs.1

def batchClock (R d : ℕ) := 3*clock R d + R^d*124 + 23

theorem batchClock_bound (hR : 0 < R) (d : ℕ) :
    batchClock R d ≤ batchFactor R * (d+1) * R^d := by
  have hclock := clock_bound hR d
  have hn : 1 ≤ R^d := Nat.one_le_pow _ _ hR
  have hm : R^d ≤ (d+1)*R^d := by rw [Nat.succ_mul]; omega
  have he : batchFactor R * (d+1) * R^d =
      3*(transformFactor R*(d+1)*R^d) + 150*((d+1)*R^d) := by unfold batchFactor; ring
  rw [batchClock, he]
  omega

theorem batch_exact (hR : 1 < R) (hsw : s ≤ w) (hl : Layout s a b c (R^d))
    (hA : CoeffBound A HA) (hB : CoeffBound B HB) (hC : CoeffBound C HC)
    (hw : Caps w R d X Y HA HB HC)
    (hctl : Controls m d a b c) (hx : Placed m a x) (hy : Placed m b y)
    (hX : Bounded x X) (hY : Bounded y Y) :
    ∃ n, Run I r s w (batch A B C) m n (batchClock R d) ∧
      Placed n a (contract A B C x y) ∧ Placed n b (action B y) ∧
      Bounded (contract A B C x y)
        ((X * growth R HA d) * (Y * growth R HB d) * growth R HC d) ∧
      Controls n d a b c ∧ Preserves m n a b c (R^d) := by
  have hR' : 0 < R := by omega
  obtain ⟨u, hr₁, hu, hxu, _, hf⟩ := transform_exact (I := I) (r := r)
    hR (by decide : 1 < 4) hsw hw.radix hw.leftCoeff hA hl.left hl.temp hl.lt
    hctl.1 hctl.2.1 hctl.2.2.2 hx hX hw.left
  have hctl₁ := hctl.move (fun i hi => hf.low hl.left.lo hl.temp.lo hi)
  have hkeep : Placed u b y :=
    hy.move fun i hi => hf _ (.inr (hl.right.upper i))
      (hl.lr.symm.outside hi) (hl.rt.outside hi)
  obtain ⟨v, hr₂, hv, hyv, hreg, hg⟩ := transform_exact (I := I) (r := r)
    hR (by decide : 2 < 4) hsw hw.radix hw.rightCoeff hB hl.right hl.temp hl.rt
    hctl₁.1 hctl₁.2.2.1 hctl₁.2.2.2 hkeep hY hw.right
  have hctl₂ := hctl₁.move (fun i hi => hg.low hl.right.lo hl.temp.lo hi)
  have hkeep' : Placed v a (action A x) :=
    hu.move fun i hi => hg _ (.inr (hl.left.upper i)) (hl.lr.outside hi) (hl.lt.outside hi)
  have hprod : X*growth R HA d * (Y*growth R HB d) ≤ w := by
    have hpos : 1 ≤ growth R HC d := Nat.one_le_pow _ _ (Nat.mul_pos hR' hC.1)
    have hm := Nat.mul_le_mul_left (X*growth R HA d * (Y*growth R HB d)) hpos
    rw [Nat.mul_one] at hm
    exact hm.trans hw.result
  obtain ⟨z, hr₃, hz, hh⟩ := pointwise_run (I := I) (r := r) hl.left hl.right hl.lr hsw
    hctl₂.2.1 hctl₂.2.2.1 hreg.size hreg.one (Placed.cap hR' hkeep' hxu) (Placed.cap hR' hv hyv)
    hw.left hw.right hprod
  have hctl₃ := hctl₂.move (fun i hi => hh.low (le_trans (by decide : 9 ≤ 16)
    hl.left.1) (by omega : i < 9))
  have hy' : Placed z b (action B y) :=
    hv.move fun i hi => hh.high (hl.right.upper i) (hl.lr.symm.outside hi)
  let p : Vec R d := fun i => action A x i * action B y i
  have hp : Placed z a p := by
    intro i
    rw [hz _ (offset_lt i), hkeep' i, hv i]
  have hp' : Bounded p (X * growth R HA d * (Y * growth R HB d)) := by
    intro i
    rw [show p i = action A x i * action B y i from rfl, Int.natAbs_mul]
    exact Nat.mul_le_mul (hxu i) (hyv i)
  obtain ⟨n, hr₄, hn, hbnd, _, hj⟩ := transform_exact (I := I) (r := r)
    hR (by decide : 1 < 4) hsw hw.radix hw.outputCoeff hC hl.left hl.temp hl.lt
    hctl₃.1 hctl₃.2.1 hctl₃.2.2.2 hp hp' hw.result
  have hctl₄ := hctl₃.move (fun i hi => hj.low hl.left.lo hl.temp.lo hi)
  have hy'' : Placed n b (action B y) :=
    hy'.move fun i hi => hj _ (.inr (hl.right.upper i))
      (hl.lr.symm.outside hi) (hl.rt.outside hi)
  have hfinal : action C p = contract A B C x y := tensor_eq_contract _ _ _ _ _
  rw [hfinal] at hn hbnd
  have hrun := Run.seq hr₁ (Run.seq hr₂ (Run.seq hr₃ hr₄))
  rw [show batchClock R d =
    clock R d + (clock R d + ((20+R^d*124)+clock R d+1)+1)+1 by unfold batchClock; omega]
  refine ⟨n, hrun, hn, hy'', hbnd, hctl₄, ?_⟩
  intro i hi hoa hob hoc
  exact (hj i hi hoa hoc).trans ((hh i (by omega) hoa).trans
    ((hg i hi hob hoc).trans (hf i hi hoa hoc)))

theorem batch_run (hR : 1 < R) (hsw : s ≤ w) (hl : Layout s a b c (R^d))
    (hA : CoeffBound A HA) (hB : CoeffBound B HB) (hC : CoeffBound C HC)
    (hw : Caps w R d X Y HA HB HC)
    (hctl : Controls m d a b c) (hx : Placed m a x) (hy : Placed m b y)
    (hX : Bounded x X) (hY : Bounded y Y) :
    ∃ n t, Run I r s w (batch A B C) m n t ∧ t ≤ batchFactor R * (d+1) * R^d ∧
      Placed n a (contract A B C x y) ∧ Placed n b (action B y) ∧
      Bounded (contract A B C x y)
        ((X * growth R HA d) * (Y * growth R HB d) * growth R HC d) ∧
      Controls n d a b c ∧ Preserves m n a b c (R^d) := by
  obtain ⟨n, hr, h⟩ := batch_exact (I := I) (r := r)
    hR hsw hl hA hB hC hw hctl hx hy hX hY
  exact ⟨n, _, hr, batchClock_bound (by omega) d, h⟩

end Word3.Kron
