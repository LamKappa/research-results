import Word3.ZeroRows

/-!
A uniform bit envelope for each of the bounded integer quantities, including
the signed partial sums and the actual scalar decoder's high-water mark.
N denotes n+2. Constants c, A, D, h and K do not depend on n.
-/

namespace Word3.Zero

variable {X N c A D h d K j R F G : ℕ}

structure Scale (X d A D R F G : ℕ) : Prop where
  pos : 2 ≤ X
  score : d * D^2 + 1 ≤ X
  terms : 6*d + 1 ≤ X
  atom : atomBound A ≤ X
  records : R ≤ X
  left : F ≤ X
  right : G ≤ X

def scaleExp (c A D h : ℕ) : ℕ := 10 + c + atomBound A + D^2 + h

theorem fixed_le_pow (hN : 2 ≤ N) (m : ℕ) : m ≤ N^m :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hN _)

theorem succ_le_pow {m e : ℕ} (hN : 2 ≤ N) (hm : m ≤ N^e) : m+1 ≤ N^(e+1) := by
  rw [Nat.pow_succ]
  have hp : 1 ≤ N^e := Nat.one_le_pow _ _ (by omega)
  have hmul := Nat.mul_le_mul_left (N^e) hN
  omega

theorem make_scale (hN : 2 ≤ N) (hd : d ≤ c * (N.log2+1))
    (hr : R ≤ N^2) (hf : F ≤ N^h) (hg : G ≤ N^h) :
    Scale (N ^ scaleExp c A D h) d A D R F G := by
  have hn : 0 < N := by omega
  have hl : N.log2+1 ≤ N := Nat.add_one_le_iff.mpr
    ((Nat.log2_lt (by omega : N ≠ 0)).mpr Nat.lt_two_pow_self)
  have hd' : d ≤ N^(c+1) := by
    rw [Nat.pow_succ]
    exact hd.trans (Nat.mul_le_mul (fixed_le_pow hN c) hl)
  have hs : d * D^2 + 1 ≤ N^(c+1+D^2+1) := by
    apply succ_le_pow hN
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hd' (fixed_le_pow hN _)
  have ht : 6*d+1 ≤ N^(6+(c+1)+1) := by
    apply succ_le_pow hN
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (fixed_le_pow hN 6) hd'
  have hep : ∀ e ≤ scaleExp c A D h, N^e ≤ N^scaleExp c A D h :=
    fun _ he => Nat.pow_le_pow_right hn he
  constructor
  · exact hN.trans (by simpa using hep 1 (by unfold scaleExp; omega))
  · exact hs.trans (hep _ (by unfold scaleExp; omega))
  · exact ht.trans (hep _ (by unfold scaleExp; omega))
  · exact (fixed_le_pow hN _).trans (hep _ (by unfold scaleExp; omega))
  · exact hr.trans (hep _ (by unfold scaleExp; omega))
  · exact hf.trans (hep _ (by unfold scaleExp; omega))
  · exact hg.trans (hep _ (by unfold scaleExp; omega))

theorem Scale.source (hs : Scale X d A D R F G) (j : ℕ) :
    F * atomBound A ^ j ≤ X^(1+j) ∧ G * atomBound A ^ j ≤ X^(1+j) := by
  rw [pow_add, pow_one]
  exact ⟨Nat.mul_le_mul hs.left (Nat.pow_le_pow_left hs.atom _),
    Nat.mul_le_mul hs.right (Nat.pow_le_pow_left hs.atom _)⟩

theorem Scale.read (hs : Scale X d A D R F G) (j : ℕ) :
    readBound A F G R j ≤ X^(3+2*j) := by
  rw [readBound, show 3+2*j = 1+((1+j)+(1+j)) by omega, pow_add, pow_one, pow_add]
  exact Nat.mul_le_mul hs.records (Nat.mul_le_mul (hs.source j).1 (hs.source j).2)

theorem Scale.assembly (hs : Scale X d A D R F G) (j : ℕ) :
    assemblyBound d A F G R j ≤ X^(3+4*j) := by
  rw [assemblyBound, show 3+4*j = j+((3+2*j)+j) by omega, pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left ((Nat.le_succ _).trans hs.terms) _)
    (Nat.mul_le_mul (hs.read _) (Nat.pow_le_pow_left hs.atom _))

theorem Scale.recovery (hs : Scale X d A D R F G) (K : ℕ) :
    inputBound (d * D^2) K R (F * G) * (d * D^2+1)^(2*K) ≤ X^(4+4*K) := by
  have hi : R * (F * G * (d * D^2 + 1)^(2*K)) ≤ X^(3+2*K) := by
    rw [show 3+2*K = 1+((1+1)+(2*K)) by omega, pow_add, pow_one, pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul hs.records (Nat.mul_le_mul (Nat.mul_le_mul hs.left hs.right)
      (Nat.pow_le_pow_left hs.score _))
  rw [inputBound, Nat.add_comm 1, show 4+4*K = (3+2*K+1)+(2*K) by omega, pow_add]
  exact Nat.mul_le_mul (succ_le_pow hs.pos hi) (Nat.pow_le_pow_left hs.score _)

def magnitudeBits (N c A D h K : ℕ) :=
  (N.log2 + 1) * (scaleExp c A D h * (4+8*K) + 1)

theorem bits_of_scale {m e : ℕ} (hN : 2 ≤ N) (he : e ≤ 4+8*K)
    (hm : m ≤ (N^scaleExp c A D h)^e) :
    m < 2^magnitudeBits N c A D h K := by
  have hn : 0 < N := by omega
  rw [← Nat.pow_mul] at hm
  have hu := (Nat.pow_le_pow_right hn (Nat.mul_le_mul_left (scaleExp c A D h) he))
  have hs := succ_le_pow hN (hm.trans hu)
  unfold magnitudeBits
  rw [Nat.pow_mul]
  exact Nat.lt_of_succ_le (hs.trans (Nat.pow_le_pow_left Nat.lt_log2_self.le _))

/-- Every coefficient, source factor, read and partial assembly with j ≤ 2K
    lies strictly below the same power of two. The caller supplies one extra sign bit. -/
theorem read_width (hN : 2 ≤ N) (hd : d ≤ c * (N.log2+1))
    (hr : R ≤ N^2) (hf : F ≤ N^h) (hg : G ≤ N^h) (hj : j ≤ 2*K) :
    let M := 2^magnitudeBits N c A D h K
    atomBound A ^ j < M ∧ F * atomBound A ^ j < M ∧ G * atomBound A ^ j < M ∧
    readBound A F G R j < M ∧ assemblyBound d A F G R j < M ∧
    inputBound (d*D^2) K R (F * G) * (d*D^2+1)^(2*K) < M := by
  have hs := make_scale (A := A) (D := D) hN hd hr hf hg
  exact ⟨bits_of_scale hN (by omega) (Nat.pow_le_pow_left hs.atom j),
    bits_of_scale hN (by omega) (hs.source j).1,
    bits_of_scale hN (by omega) (hs.source j).2,
    bits_of_scale hN (by omega) (hs.read j),
    bits_of_scale hN (by omega) (hs.assembly j),
    bits_of_scale hN (by omega) (hs.recovery K)⟩

end Word3.Zero
