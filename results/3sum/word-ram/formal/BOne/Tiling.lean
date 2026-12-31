import BOne.Letters
import BOne.TrialBounds
import Word3.Transforms

/-! Choose a constant stride of the repetition variable so that the
rank prefix has the desired length exactly. Every division is at the
level of the choice of constant block parameters. -/
set_option autoImplicit false
namespace BOne.Seven

abbrev prefixBits := 39264330
abbrev suffixBits := 303078300
abbrev prefixGroups (n : ℕ) := prefixBits*n
abbrev suffixGroups (n : ℕ) := suffixBits*n
def groups (n : ℕ) := prefixGroups n + suffixGroups n
def depth (J u n : ℕ) := J*(groups n*u)

theorem groups_eq (n : ℕ) : groups n = rankBits*n := by
  unfold groups prefixGroups suffixGroups
  rw [← Nat.add_mul];rfl

theorem identities :
    shortBits ≤ suffixBits ∧ prefixBits + memBits = timeBits ∧
    suffixBits + tailBits = memBits ∧ rankBits + tailBits = timeBits ∧
    prefixBits + shortBits + tailBits ≤ timeBits := by decide

theorem batch_exponent (f k J u n : ℕ) :
    (volume rankBits (k*J)^u)^(f*n) = volume f (k*depth J u n) := by
  rw [volume,volume,←pow_mul,←pow_mul,depth,groups_eq]
  congr 1
  ring

theorem batch_pos {n : ℕ} (hn : 0 < n) : 0 < prefixGroups n + suffixGroups n := by
  change 0 < groups n
  rw [groups_eq]
  exact Nat.mul_pos (by decide) hn

theorem freq_range {p m s : ℕ} [Fact p.Prime] (hp : tailBits ≤ digits p) :
    p^(tailBits*m*s) ≤ Word3.Transform.width p ^ (tailBits*m*s) ∧
    Word3.Transform.width p ^ (tailBits*m*s) ≤ volume (tailBits+1) (length p m*s) := by
  obtain ⟨ha,hb⟩ := Word3.Transform.width_lt p
  refine ⟨Nat.pow_le_pow_left ha _,(Nat.pow_le_pow_left hb.le _).trans ?_⟩
  rw [mul_pow,add_comm tailBits 1,← volume_mul]
  have he : 2^(tailBits*m*s) ≤ volume 1 (length p m*s) := by
    rw [volume,one_mul,length]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right m hp).trans_eq (Nat.mul_comm _ _)))
  exact Nat.mul_le_mul he (repeated_range (Fact.out : p.Prime).one_lt (by decide) hp).2

variable {k l h X R P F Z : ℕ}

/-- Counts for one layer before polylogarithmic overhead. In particular,
the number of query reads is not multiplied by the tail frequencies. -/
theorem batch_counts (hp : P = volume prefixBits k)
    (hr : R = volume suffixBits k)
    (hf : F ≤ volume (tailBits+1) k)
    (hx : X ≤ volume shortBits k)
    (hz : Z ≤ volume memBits k) :
    R*F ≤ volume (memBits+1) k ∧
    P*(R*F) ≤ volume (timeBits+1) k ∧
    P*X*F ≤ volume (timeBits+1) k ∧
    P*Z ≤ volume timeBits k ∧ X ≤ R := by
  have hm := mul_bound hr.le hf
  have htime := mul_bound hp.le hm
  have hread := mul_bound hp.le hz
  have hscan := mul_bound (mul_bound hp.le hx) hf
  exact ⟨hm, htime, hscan.trans (volume_mono _ (by decide)), hread,
    hx.trans ((volume_mono k identities.1).trans_eq hr.symm)⟩

end BOne.Seven
