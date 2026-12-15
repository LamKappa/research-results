import IntegerAP

/-!
A uniform short-word surcharge on the ticks of the integer evaluator.
The charge is in word-width squares. The gate-to-bit simulation uses
schoolbook multiplication and division with remainder on ordinary words.
The wide-register operations do not incur a magnitude-dependent surcharge.
-/
noncomputable section
namespace IntegerAP
open RealT4

def price (u : ℕ) (X : List AP.Left) (Y : List AP.Right) (Q : List AP.Ask) :=
  ticks u X Y Q * (AP.wordBits u)^2

theorem priced {u n : ℕ} {X : List AP.Left} {Y : List AP.Right} {Q : List AP.Ask}
    (s : AP.RawOK u 1 X Y Q) (hn : 1 ≤ n) (hx : X.length ≤ n)
    (hy : Y.length ≤ 4*n) (hq : Q.length ≤ 4*n) :
    price u X Y Q ≤ 10^11 * n * slack (4*n)^5 * (u+1)^4 := by
  let W := n * slack (4*n)^5
  have hw : n ≤ W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (slack_pos _) (n:=5))
  have hq' := Nat.mul_le_mul hq (Nat.pow_le_pow_left (slack_mono hq) 5)
  rw [Nat.mul_assoc] at hq'
  change _ ≤ 4*W at hq'
  have hs : AP.work X.length Y.length Q.length 1 ≤ 10*W := by
    unfold AP.work
    rw [one_mul]
    omega
  have hd : AP.mainBound u X.length Y.length Q.length 1 ≤ 3000000*W*(u+1)^2 := by
    unfold AP.mainBound
    apply Nat.mul_le_mul_right
    omega
  have hle : W ≤ W*(u+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have ht : ticks u X Y Q ≤ 4000000*W*(u+1)^2 := by
    apply (ticks_le s).trans
    unfold AP.footprint
    rw [Nat.mul_assoc 4000000 W]
    rw [Nat.mul_assoc 3000000 W] at hd
    omega
  have hu : AP.wordBits u ≤ 30*(u+1) := by unfold AP.wordBits; omega
  calc
    _ ≤ 4000000*W*(u+1)^2 * (30*(u+1))^2 := Nat.mul_le_mul ht (Nat.pow_le_pow_left hu 2)
    _ = 3600000000 * (n * slack (4*n)^5 * (u+1)^4) := by unfold W; ring
    _ ≤ 10^11 * (n * slack (4*n)^5 * (u+1)^4) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

end IntegerAP
