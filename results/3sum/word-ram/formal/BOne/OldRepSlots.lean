import BOne.OldRepPlace

/- Adapted from Word3/RepSlots.lean in the W1 proof. Fixed B1 layout and dimensions. -/

/-! Counts and lists occupy distinct ranges. In particular, an empty
second or third list cannot clobber a count belonging to an earlier one. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace BOne.Setup
open Word3
open Ram Source Trie Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Rig κ p m k}
variable {x : Data T w} {D : Device} {y z : Store}
  {N M : Data T w → ℕ} {v : (x : Data T w) → Fin (N x) → ℤ}
  {i j : ℕ}

def ColReady (i : ℕ) {N : Data T w → ℕ}
    (v : (x : Data T w) → Fin (N x) → ℤ) (x : Data T w) (y : Store) :=
  Primaries y (totals i x) (listAt i x) (v x)

theorem list_alive (h : N x ≤ x.n) (hi : i < 3) (g : ColReady i v x y)
    (keep : ∀ t, ranks x ≤ t → t < listEnd x → z t = y t) : ColReady i v x z := by
  have a := header_low x i
  have b := (header_high x i (by omega)).trans_le (seq_at x (Nat.zero_le i))
  have u := before_next x hi
  rw [last_list] at u
  constructor
  · exact (keep _ a (by omega)).trans g.1
  · intro t
    have ht := t.isLt.trans_le (primaries_length _)
    exact (keep _ (by omega) (by omega)).trans (g.2 t)

theorem list_earlier (h : N x ≤ x.n) (hi : i < j) (hj : j < 3) (g : ColReady i v x y)
    (keep : Sieve.Guard (memory T w) M (totals j) (listAt j) x y z) : ColReady i v x z := by
  have lower' := (bank_low x 7).trans (bank_le x)
  have ha := header_low x i
  have hb := (header_high x i (by omega)).trans_le (seq_at x (Nat.zero_le i))
  have hc := (header_high x j (by omega)).trans_le (seq_at x (Nat.zero_le i))
  have h₀ := before_next x hi
  have hn : totals i x < totals j x := Nat.add_lt_add_left (Nat.add_lt_add_left hi _) _
  constructor
  · exact (keep _ (.inr (lower'.trans ha)) hn.ne (.inl (by omega))).trans g.1
  · intro t
    have ht := t.isLt.trans_le (primaries_length _)
    exact (keep _ (.inr (show front x ≤ listAt i x+t.val by omega))
      (by omega) (.inl (by omega))).trans (g.2 t)

theorem list_frame (h : N x ≤ x.n) (hi : i < 3)
    (keep : Sieve.Guard (memory T w) N (totals i) (listAt i) x y z) :
    ArrayRun.Frame (memory T w) ranks listEnd x y z := by
  have a := header_low x i
  have b := (header_high x i (by omega)).trans_le (seq_at x (Nat.zero_le i))
  have u := before_next x hi
  rw [last_list] at u
  intro l _ e t
  exact keep l e (by omega) (by omega)

end BOne.Setup
