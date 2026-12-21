import Word3.StreamDivide

/-! Same run from compact operands to rescaled integer results. The
    denominator is built from fixed bases with d and e read from headers. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l i j a b c o R d Y Z e N t h u v A B : ℕ}
    {P : Locations} {x : Index i d → Vec Y e} {y : Index j d → Vec Y e}

def Pipeline.finish (T : Pipeline i j a b c o R Y Z) (A B : ℕ) :=
  Code.seq T.code (divide A B Y)

def Pipeline.finishedTicks (T : Pipeline i j a b c o R Y Z) (d e : ℕ) :=
  T.ticks d e + (312+39*d+78*e+90*(o^d*Y^e)) + 1

def Pipeline.finishedWidth (T : Pipeline i j a b c o R Y Z) (A B t h u v : ℕ) :=
  T.width t h u v + bits (T.finish A B).size + bits Y + bits A + bits B +
    (t*bits A+h*bits B)

def Pipeline.result (T : Pipeline i j a b c o R Y Z) (A B : ℕ)
    (x : Index i d → Vec Y e) (y : Index j d → Vec Y e) :=
  fun r k => T.value x y r k / (scalar A B d e : ℤ)

theorem scalar_width (A B : ℕ) (hR : 1 < R) (hZ : 1 < Z)
    (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h) :
    scalar A B d e ≤ N^(t*bits A + h*bits B) := by
  rw [scalar,Nat.pow_add,Nat.pow_mul,Nat.pow_mul N]
  refine Nat.mul_le_mul ?_ ?_
  · have ha := Nat.pow_le_pow_left (fixed_le hR A) d
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul] at ha
    exact ha.trans (Nat.pow_le_pow_left hr _)
  · have hb := Nat.pow_le_pow_left (fixed_le hZ B) e
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul] at hb
    exact hb.trans (Nat.pow_le_pow_left hz _)

def fullFactor (a b c R Z : ℕ) := 2300 + chainFactor a b c R + 3*tailFactor Z

theorem Pipeline.finished_bound (T : Pipeline i j a b c o R Y Z)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (d e : ℕ) :
    T.finishedTicks d e ≤ fullFactor a b c R Z * ((d+e+1)*(Z^e*R^d)) := by
  let M := (d+e+1)*(Z^e*R^d)
  have h₀ := T.ticks_bound ha hb hc hR hZ hi hj ho d e
  have hp : 1 ≤ Z^e*R^d := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have h₁ : d+e+1 ≤ M := by simpa [M] using Nat.mul_le_mul_left (d+e+1) hp
  have h₂ : Z^e*R^d ≤ M := by unfold M; rw [Nat.succ_mul]; omega
  have hout : o^d*Y^e ≤ M := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (radix_le T.front.left) e) (T.small d).2.2).trans h₂
  have hf : Z^e*(chainFactor a b c R*((d+1)*R^d)) ≤ chainFactor a b c R*M := by
    rw [show Z^e*(chainFactor a b c R*((d+1)*R^d)) =
      chainFactor a b c R*((d+1)*(Z^e*R^d)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hg : 3*R^d*(tailFactor Z*((e+1)*Z^e)) ≤ 3*tailFactor Z*M := by
    rw [show 3*R^d*(tailFactor Z*((e+1)*Z^e)) =
      3*tailFactor Z*((e+1)*(Z^e*R^d)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  change T.finishedTicks d e ≤ fullFactor a b c R Z * M
  rw [Pipeline.finishedTicks,fullFactor,Nat.add_mul _ (3*tailFactor Z),Nat.add_mul 2300]
  omega

theorem finish_run (T : Pipeline i j a b c o R Y Z)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (hY : 0 < Y)
    (hA : 0 < A) (hB : 0 < B)
    (hN : 2 ≤ N) (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h)
    (hl : Room s i j a b c o R d Y Z e P) (hsw : s ≤ w)
    (hw : N^T.finishedWidth A B t h u v ≤ w)
    (hm : Headers P i j a b c o R d Y Z e m) (hfit : Fits w m)
    (hx : Slab m P.left (numbered x)) (hy : Slab m P.right (numbered y))
    (hX : ∀ k, Bounded (x k) (N^u)) (hV : ∀ k, Bounded (y k) (N^v)) :
    (T.finish A B).size ≤ w ∧
    ∃ n, Run I l s w (T.finish A B) m n (T.finishedTicks d e) ∧ Fits w n ∧
      T.finishedTicks d e ≤ fullFactor a b c R Z * ((d+e+1)*(Z^e*R^d)) ∧
      Slab n P.result (numbered (T.result A B x y)) ∧
      Headers P i j a b c o R d Y Z e n ∧ FullGuard P R d o Y Z e m n := by
  have he : ∀ k ≤ T.finishedWidth A B t h u v, N^k ≤ w :=
    fun _ h => (Nat.pow_le_pow_right (by omega) h).trans hw
  have hcode := (fixed_le hN (T.finish A B).size).trans (he _ (by unfold Pipeline.finishedWidth; omega))
  have hwidth := he (T.width t h u v) (by unfold Pipeline.finishedWidth; omega)
  have hwA := (fixed_le hN A).trans (he _ (by unfold Pipeline.finishedWidth; omega))
  have hwB := (fixed_le hN B).trans (he _ (by unfold Pipeline.finishedWidth; omega))
  have hwY := (fixed_le hN Y).trans (he _ (by unfold Pipeline.finishedWidth; omega))
  have hscl := (scalar_width A B hR hZ hr hz).trans (he _ (by unfold Pipeline.finishedWidth; omega))
  obtain ⟨_,z,hr₁,hout,hz',hf,_⟩ := pipeline_run (I := I) (l := l) T
    ha hb hc hR hZ hN hr hz hl hsw hwidth hm hx hy hX hV
  have h₀ := hl.result
  have hroom := hl
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hroom
  unfold workEnd at h1
  have hpow := Nat.pow_le_pow_left (radix_le T.front.left) e
  obtain ⟨n,hr₂,hval,hg⟩ := divide_run (I := I) (l := l)
    h₀ (by omega) hsw hA hB hY hz'.main.first.depth hz'.left.spec.depth
    hz'.last.spec.count hz'.last.spec.dst (hr₁.safe hfit)
    hwA hwB hwY (by omega) hscl
  have hrun := Run.seq hr₁ hr₂
  refine ⟨hcode,n,hrun,hrun.safe hfit,T.finished_bound ha hb hc hR hZ hi hj ho _ _,?_,?_,?_⟩
  · intro l j
    have hidx := block_lt l.isLt (offset_lt j)
    rw [Nat.add_assoc, hval _ hidx, ← Nat.add_assoc, hout l j]
    rfl
  · exact hz'.move (fun i h₁ h₂ => hg.high (by omega) (.inl (by omega)))
  · intro i hh hi'
    have h := hf i hh hi'
    unfold workEnd at hi'
    exact (hg.high (by omega) (by unfold Outside; omega)).trans h

end Word3.Stream
