import RealT4.Base

/-! Progression-free row codes. Append the squared norm instead of
searching for a large level set. This includes r=1 and all incomplete last levels. -/
namespace RealT4.Sphere

def digits (R : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, n => digits R h (n/R) * (2*R) + n%R

def energy (R : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, n => energy R h (n/R) + (n%R)^2

def code (R h n : ℕ) : ℕ := energy R h n * (2*R)^h + digits R h n
def span (R h : ℕ) : ℕ := (h * R^2 + 1) * (2*R)^h

theorem small_digits {R : ℕ} (p : 0 < R) (h n : ℕ) : digits R h n < (2*R)^h := by
  induction h generalizing n with
  | zero => simp [digits]
  | succ h ih =>
    rw [digits, pow_succ]
    have hb := Nat.mul_le_mul_right (2*R) (ih (n/R))
    rw [Nat.succ_mul] at hb
    have := Nat.mod_lt n p
    omega

theorem small_energy {R : ℕ} (p : 0 < R) (h n : ℕ) : energy R h n ≤ h * R^2 := by
  induction h generalizing n with
  | zero => simp [energy]
  | succ h ih =>
    rw [energy, Nat.succ_mul]
    exact Nat.add_le_add (ih _) (Nat.pow_le_pow_left (Nat.mod_lt n p).le 2)

theorem small_code {R : ℕ} (p : 0 < R) (h n : ℕ) : code R h n < span R h := by
  unfold code span
  rw [Nat.succ_mul (h*R^2)]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (small_energy p _ _))
    (small_digits p _ _)

theorem no_carries {R : ℕ} (p : 0 < R) (h i j : ℕ) :
    digits R h i + digits R h j < (2*R)^h := by
  induction h generalizing i j with
  | zero => simp [digits]
  | succ h ih =>
    rw [digits, digits, pow_succ]
    have he := Nat.mul_le_mul_right (2*R) (ih (i/R) (j/R))
    rw [Nat.succ_mul, Nat.add_mul] at he
    have := Nat.mod_lt i p
    have := Nat.mod_lt j p
    omega

private theorem squares {a b c : ℕ} (h : a+b=c+c) :
    c^2+c^2 ≤ a^2+b^2 ∧ (a^2+b^2=c^2+c^2 → a=c ∧ b=c) := by
  have sq := congrArg (fun n : ℕ => n^2) h
  constructor
  · rcases le_total a b with hle|hle <;> nlinarith
  · intro e
    rcases lt_trichotomy a b with hlt|heq|hgt
    · nlinarith
    · omega
    · nlinarith

private theorem energy_mid {R : ℕ} (p : 0 < R) (h i j t : ℕ)
    (hi : i < R^h) (hj : j < R^h) (ht : t < R^h)
    (hh : digits R h i + digits R h j = digits R h t + digits R h t) :
    energy R h t + energy R h t ≤ energy R h i + energy R h j ∧
    (energy R h i + energy R h j = energy R h t + energy R h t → i=t ∧ j=t) := by
  induction h generalizing i j t with
  | zero =>
    simp [energy]
    simp only [pow_zero] at hi hj ht
    omega
  | succ h ih =>
    rw [pow_succ] at hi hj ht
    rw [digits, digits, digits] at hh
    have hv : (digits R h (i/R) + digits R h (j/R))*(2*R) + (i%R+j%R) =
        (digits R h (t/R) + digits R h (t/R))*(2*R) + (t%R+t%R) := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    have ha := Nat.mod_lt i p
    have hb := Nat.mod_lt j p
    have hc := Nat.mod_lt t p
    obtain ⟨htop,hlow⟩ := (radix (by omega) (by omega)).mp hv
    obtain ⟨s₀,s₁⟩ := squares hlow
    obtain ⟨u₀,u₁⟩ := ih (i/R) (j/R) (t/R) ((Nat.div_lt_iff_lt_mul p).mpr hi)
      ((Nat.div_lt_iff_lt_mul p).mpr hj) ((Nat.div_lt_iff_lt_mul p).mpr ht) htop
    rw [energy,energy,energy]
    refine ⟨by omega, fun hsum => ?_⟩
    obtain ⟨d₁,d₂⟩ := u₁ (by omega)
    obtain ⟨r₁,r₂⟩ := s₁ (by omega)
    have ei := Nat.mod_add_div i R
    have ej := Nat.mod_add_div j R
    rw [d₁,r₁, Nat.mod_add_div] at ei
    rw [d₂,r₂, Nat.mod_add_div] at ej
    exact ⟨ei.symm,ej.symm⟩

theorem strict_mid {R h i j t : ℕ} (p : 0 < R)
    (hi : i < R^h) (hj : j < R^h) (ht : t < R^h)
    (he : code R h i + code R h j = 2 * code R h t) : i=t ∧ j=t := by
  unfold code at he
  rw [two_mul (energy R h t * (2*R)^h + digits R h t)] at he
  have hs : (energy R h i + energy R h j) * (2*R)^h + (digits R h i + digits R h j) =
      (energy R h t + energy R h t) * (2*R)^h + (digits R h t + digits R h t) := by
    rw [Nat.add_mul,Nat.add_mul]; omega
  obtain ⟨h₁,h₂⟩ := (radix (no_carries p h i j) (no_carries p h t t)).mp hs
  exact (energy_mid p h i j t hi hj ht h₂).2 h₁

end RealT4.Sphere
