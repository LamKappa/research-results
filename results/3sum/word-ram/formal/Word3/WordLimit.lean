import Word3.Dispatch
import Mathlib.Data.Nat.Log

/-! A fixed increase of the word coefficient covers all literal code,
the finite-branch threshold, addresses and original input cells. -/
namespace Word3.Entry
open Ram

def degree (κ h : ℕ) := 12+κ+2*h

theorem fixed_le (n b : ℕ) : b ≤ limit n b :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)

theorem mono {a b : ℕ} (n : ℕ) (h : a ≤ b) : limit n a ≤ limit n b :=
  Nat.pow_le_pow_right (by omega) h

theorem bound (n κ h : ℕ) : Direct.Wide κ h n (limit n (degree κ h)) := by
  have h2 : 2 ≤ n+2 := by omega
  have h3 : 3 ≤ (n+2)^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left h2 _)
  have h4 : 70 ≤ (n+2)^7 := (by decide : 70 ≤ 2^7).trans (Nat.pow_le_pow_left h2 _)
  have hp : ∀ i ≤ degree κ h, (n+2)^i ≤ limit n (degree κ h) :=
    fun _ hi => mono n hi
  constructor
  · calc
      _ ≤ 70 * (n+2) := by unfold Direct.directWords;omega
      _ ≤ (n+2)^7 * (n+2) := Nat.mul_le_mul_right _ h4
      _ = (n+2)^8 := (pow_succ _ 7).symm
      _ ≤ _ := hp _ (by unfold degree;omega)
  · refine (Nat.mul_le_mul h3 (Nat.pow_le_pow_left (by omega : n ≤ n+2) κ)).trans ?_
    rw [← pow_add]; exact hp _ (by unfold degree;omega)
  · exact hp _ (by unfold degree;omega)
  · exact (Nat.pow_le_pow_left (by omega : n ≤ n+2) 2).trans (hp _ (by unfold degree;omega))
  · rw [←pow_add]; exact hp _ (by unfold degree;omega)
  · refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : n ≤ n+2) 2)).trans ?_
    rw [←pow_add,←pow_add];exact hp _ (by unfold degree;omega)

theorem widen {n κ h e : ℕ} (he : degree κ h ≤ e) :
    Direct.Wide κ h n (limit n e) := by
  have x := bound n κ h
  have m := mono n he
  exact ⟨x.control.trans m,x.values.trans m,x.weights.trans m,x.counts.trans m,
    x.products.trans m,x.sums.trans m⟩

theorem signed_width {n e : ℕ} :
    0 < limit n e ∧ limit n e < 2^(e*((n+2).log2+1)+1) := by
  have h := (Nat.log2_lt (by omega : n+2 ≠ 0)).mp (show (n+2).log2 < (n+2).log2+1 by omega)
  constructor
  · exact Nat.pow_pos (by omega)
  · refine (Nat.pow_le_pow_left h.le e).trans_lt ?_
    rw [←pow_mul,Nat.mul_comm _ e]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem original {x : Instance} {n κ h e : ℕ} (hx : Admissible x n κ h)
    (he : degree κ h ≤ e) : Fits (limit n e) (x.tape n) ∧ inputWords n ≤ limit n e := by
  have h := widen (n:=n) he
  have a := h.control
  have b := h.values
  unfold Direct.directWords at a
  exact ⟨hx.tape_short (by omega) h.weights (by omega),by unfold inputWords;omega⟩

theorem clock_direct {n u : ℕ} (h : n ≤ u) : Direct.directTime n ≤ Direct.directTime u := by
  unfold Direct.directTime
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega)
    (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _)) _

end Word3.Entry
