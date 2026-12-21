import Word3.RankBinInput

/-! Explicit linear scratch and polynomial-in-d times linear-in-n running
time for B. Only p and k occur in the cost coefficients and fixed code. -/

namespace Word3.Rank.BinData
open Partition
variable {A : Type} [DecidableEq A] {p d h l k s w K base n : ℕ} [hp : Fact p.Prime]
variable {P : Plan p d h l} {D : Data A p d} {S : Shared} {L R C : Side A}

def perRecord (p k : ℕ) :=
  k*68 + 141 + (54*p^k + 329 + (p^k)^k*(k*68+34)+39)

def fixedCost (_p k d : ℕ) := d^k*(k*85+432)+17*k+525
def rate (p k d : ℕ) := 54*p+451+d^k*perRecord p k

theorem side_eq (p k d n : ℕ) :
    sideTime p k d n = fixedCost p k d + rate p k d * n := by
  unfold sideTime sideTicks Partition.price totalTicks cost fixedCost rate perRecord
  rw [price_eq]
  ring

theorem triple_eq (p k d a b c : ℕ) :
    tripleTime p k d a b c = 3 * fixedCost p k d + rate p k d * (a+b+c)+36 := by
  unfold tripleTime
  rw [side_eq,side_eq,side_eq]
  ring

def timeCoeff (p k : ℕ) := 3 * (k*85+432+17*k+525) +
  (54*p+451+perRecord p k) * 3 + 36

theorem triple_linear (p k d n a b c : ℕ) (hd : 0 < d) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    tripleTime p k d a b c ≤ timeCoeff p k * ((n+1)*d^k) := by
  have hpow : 1 ≤ d^k := Nat.pow_pos hd
  have hn : a+b+c ≤ (n+1)*3 := by omega
  have hfixed : fixedCost p k d ≤ d^k*(k*85+432+17*k+525) := by
    unfold fixedCost
    rw [mul_add (d^k) _ 525,mul_add (d^k) _ (17*k)]
    have h₁ := Nat.mul_le_mul_right (17*k) hpow
    have h₂ := Nat.mul_le_mul_right 525 hpow
    rw [one_mul] at h₁ h₂
    omega
  have hr : rate p k d ≤ d^k*(54*p+451+perRecord p k) := by
    unfold rate
    rw [mul_add (d^k)]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hpow) _
  have ht : d^k ≤ (n+1)*d^k := Nat.le_mul_of_pos_left _ (by omega)
  rw [triple_eq]
  calc
    _ ≤ 3*((n+1)*d^k*(k*85+432+17*k+525)) +
        d^k*(54*p+451+perRecord p k)*((n+1)*3) + 36*((n+1)*d^k) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (hfixed.trans
        (Nat.mul_le_mul_right _ ht))) (Nat.mul_le_mul hr hn))
        (Nat.le_mul_of_pos_right _ (hpow.trans ht))
    _ = _ := by unfold timeCoeff;ring

theorem Prepared.resources (H : Prepared D P S L R C base k K s w n) :
    tripleTime p k d L.loc.len R.loc.len C.loc.len ≤ timeCoeff p k * ((n+1)*d^k) ∧
      tripleEnd S L R C p k ≤ S.tmp + (2*p+2*p^k+4)*n := by
  obtain ⟨ha,hb,hc⟩ := H.lengths
  refine ⟨triple_linear _ _ _ _ _ _ _ H.Aok.dim ha hb hc,?_⟩
  rw [tripleEnd,finish_size,finish_size,finish_size]
  exact max_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _)
    (max_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _))

def capExp (p k u : ℕ) := Nat.clog 2 (3+(p^k)^k) + (u*k+1+k)

theorem cap_short (p k : ℕ) {u : ℕ} (hd : d ≤ (n+2)^u) :
    cap p k d n ≤ (n+2)^capExp p k u := by
  let B := n+2
  have hB : 2 ≤ B := by unfold B;omega
  have hn : n ≤ B := by unfold B;omega
  have hn' : n+1 ≤ B := by unfold B;omega
  have hb : d^k ≤ B^(u*k) := by rw [pow_mul];exact Nat.pow_le_pow_left hd _
  have ha : initialB n d k ≤ 3 * B^(u*k+1+k) := by
    unfold initialB
    calc
      _ ≤ 3*B^k*B^(u*k) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
        ((Nat.choose_le_pow _ _).trans hb)
      _ = 3 * B^(u*k+k) := by rw [pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < B) (by omega))
  have hh : d^k*limit p k n ≤ (p^k)^k*B^(u*k+1+k) := by
    unfold limit
    apply le_trans (Nat.mul_le_mul hb (Nat.mul_le_mul hn (Nat.mul_le_mul_left ((p^k)^k)
      (Nat.pow_le_pow_left hn' k))))
    rw [pow_add B (u*k+1),pow_succ B (u*k)]
    exact le_of_eq (by ring)
  unfold cap capExp
  rw [pow_add (n+2) (Nat.clog _ _)]
  apply (Nat.add_le_add ha hh).trans
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_left hB _))

end Word3.Rank.BinData
