import Word3.KronTrace

/-!
A single batch execution with simultaneous physical and arithmetic evidence.
The three histories are linked by the actual intermediate stores. The pointwise
product has its own magnitude bound, including the case of an identically zero
input on either side.
-/

namespace Word3.Kron

open Word3.Ram

variable {I m n : Store} {s w r R d a b c X Y HA HB HC : ℕ}
    {A B C : Mat R} {x y : Vec R d}

def TransformEvidence (I : Store) (r s w ptr : ℕ) (M : Mat R) (a d H V : ℕ)
    (m n : Store) : Prop :=
  ∃ p u v, Run I r s w (setup R) m p u ∧ Sweeps I r s w ptr M a d H V d 0 p n v ∧
    clock R d = u+v+1

theorem TransformEvidence.run {ptr H V : ℕ} {M : Mat R}
    (h : TransformEvidence I r s w ptr M a d H V m n) :
    Run I r s w (transform ptr M) m n (clock R d) := by
  obtain ⟨p, u, v, hs, hh, he⟩ := h
  rw [he]
  exact .seq hs hh.run

def BatchEvidence (I : Store) (r s w a b d HA HB HC X Y : ℕ) (A B C : Mat R)
    (m n : Store) : Prop :=
  ∃ z₁ z₂ z₃,
    TransformEvidence I r s w 1 A a d HA X m z₁ ∧
    TransformEvidence I r s w 2 B b d HB Y z₁ z₂ ∧
    Run I r s w pointwise z₂ z₃ (20+R^d*124) ∧
    (∀ i < R^d, z₃ (a+i) = z₂ (a+i)*z₂ (b+i) ∧
      (z₂ (a+i)).natAbs ≤ X * growth R HA d ∧
      (z₂ (b+i)).natAbs ≤ Y * growth R HB d ∧
      (z₃ (a+i)).natAbs ≤ (X * growth R HA d)*(Y * growth R HB d)) ∧
    TransformEvidence I r s w 1 C a d HC ((X*growth R HA d)*(Y*growth R HB d)) z₃ n

theorem BatchEvidence.run (h : BatchEvidence I r s w a b d HA HB HC X Y A B C m n) :
    Run I r s w (batch A B C) m n (batchClock R d) := by
  obtain ⟨z₁, z₂, z₃, h₁, h₂, h₃, _, h₄⟩ := h
  rw [show batchClock R d =
    clock R d + (clock R d + ((20+R^d*124)+clock R d+1)+1)+1 by unfold batchClock; omega]
  exact .seq h₁.run (.seq h₂.run (.seq h₃ h₄.run))

theorem batch_history {l : ℕ} (hR : 1 < R) (hsw : s ≤ w) (hl : Layout s a b c (R^d))
    (hA : CoeffBound A HA) (hB : CoeffBound B HB) (hC : CoeffBound C HC)
    (hw : Caps w R d X Y HA HB HC)
    (hctl : Controls m d a b c) (hx : Placed m a x) (hy : Placed m b y)
    (hX : Bounded x X) (hY : Bounded y Y)
    (hrun : Run I r s w (batch A B C) m n l) :
    BatchEvidence I r s w a b d HA HB HC X Y A B C m n ∧ l = batchClock R d := by
  have hR' : 0 < R := by omega
  obtain ⟨u, hr₁, hu, hxu, _, hf⟩ := transform_exact (I := I) (r := r)
    hR (by decide : 1 < 4) hsw hw.radix hw.leftCoeff hA hl.left hl.temp hl.lt
    hctl.1 hctl.2.1 hctl.2.2.2 hx hX hw.left
  have ht₁ := transform_history hR (by decide : 1 < 4) hsw hw.radix hw.leftCoeff hA
    hl.left hl.temp hl.lt hctl.1 hctl.2.1 hctl.2.2.2 hx hX hw.left hr₁
  have hctl₁ := hctl.move (fun i hi => hf.low hl.left.lo hl.temp.lo hi)
  have hkeep : Placed u b y :=
    hy.move fun i hi => hf _ (.inr (hl.right.upper i))
      (hl.lr.symm.outside hi) (hl.rt.outside hi)
  obtain ⟨v, hr₂, hv, hyv, hreg, hg⟩ := transform_exact (I := I) (r := r)
    hR (by decide : 2 < 4) hsw hw.radix hw.rightCoeff hB hl.right hl.temp hl.rt
    hctl₁.1 hctl₁.2.2.1 hctl₁.2.2.2 hkeep hY hw.right
  have ht₂ := transform_history hR (by decide : 2 < 4) hsw hw.radix hw.rightCoeff hB
    hl.right hl.temp hl.rt hctl₁.1 hctl₁.2.2.1 hctl₁.2.2.2 hkeep hY hw.right hr₂
  have hctl₂ := hctl₁.move (fun i hi => hg.low hl.right.lo hl.temp.lo hi)
  have hkeep' : Placed v a (action A x) :=
    hu.move fun i hi => hg _ (.inr (hl.left.upper i)) (hl.lr.outside hi) (hl.lt.outside hi)
  have hprod := (le_growth hR' hC.1 _ _).trans hw.result
  have hcx := Placed.cap hR' hkeep' hxu
  have hcy := Placed.cap hR' hv hyv
  obtain ⟨z, hr₃, hz, hh⟩ := pointwise_run (I := I) (r := r) hl.left hl.right hl.lr hsw
    hctl₂.2.1 hctl₂.2.2.1 hreg.size hreg.one hcx hcy hw.left hw.right hprod
  have hctl₃ := hctl₂.move (fun i hi => hh.low (le_trans (by decide : 9 ≤ 16)
    hl.left.1) (by omega : i < 9))
  let p : Vec R d := fun i => action A x i * action B y i
  have hp : Placed z a p := by
    intro i
    rw [hz _ (offset_lt i), hkeep' i, hv i]
  have hp' : Bounded p (X * growth R HA d * (Y * growth R HB d)) := by
    intro i
    rw [show p i = action A x i * action B y i from rfl, Int.natAbs_mul]
    exact Nat.mul_le_mul (hxu i) (hyv i)
  obtain ⟨n', hr₄, _⟩ := transform_exact (I := I) (r := r)
    hR (by decide : 1 < 4) hsw hw.radix hw.outputCoeff hC hl.left hl.temp hl.lt
    hctl₃.1 hctl₃.2.1 hctl₃.2.2.2 hp hp' hw.result
  have ht₄ := transform_history hR (by decide : 1 < 4) hsw hw.radix hw.outputCoeff hC
    hl.left hl.temp hl.lt hctl₃.1 hctl₃.2.1 hctl₃.2.2.2 hp hp' hw.result hr₄
  have evidence : BatchEvidence I r s w a b d HA HB HC X Y A B C m n' := by
    refine ⟨u, v, z, ht₁, ht₂, hr₃, ?_, ht₄⟩
    intro i hi
    exact ⟨hz i hi, hcx i hi, hcy i hi,
      by rw [hz i hi, Int.natAbs_mul]; exact Nat.mul_le_mul (hcx _ hi) (hcy _ hi)⟩
  obtain ⟨hstore, htime⟩ := hrun.unique evidence.run
  exact ⟨hstore.symm ▸ evidence, htime⟩

theorem batch_audited (hR : 1 < R) (hsw : s ≤ w) (hl : Layout s a b c (R^d))
    (hA : CoeffBound A HA) (hB : CoeffBound B HB) (hC : CoeffBound C HC)
    (hw : Caps w R d X Y HA HB HC)
    (hctl : Controls m d a b c) (hx : Placed m a x) (hy : Placed m b y)
    (hX : Bounded x X) (hY : Bounded y Y) :
    ∃ n, Run I r s w (batch A B C) m n (batchClock R d) ∧
      batchClock R d ≤ batchFactor R * (d+1) * R^d ∧
      BatchEvidence I r s w a b d HA HB HC X Y A B C m n ∧
      Placed n a (contract A B C x y) ∧ Placed n b (action B y) ∧
      Bounded (contract A B C x y)
        ((X * growth R HA d) * (Y * growth R HB d) * growth R HC d) ∧
      Controls n d a b c ∧ Preserves m n a b c (R^d) := by
  obtain ⟨n, hr, hrest⟩ := batch_exact (I := I) (r := r) hR hsw hl hA hB hC hw hctl hx hy hX hY
  exact ⟨n, hr, batchClock_bound (by omega) d,
    (batch_history hR hsw hl hA hB hC hw hctl hx hy hX hY hr).1, hrest⟩

end Word3.Kron
