import Word3.StreamStart

/-! The two permitted calls into the fixed physical transform library. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a b c R d g N X Y : ℕ} {op : Mode R}

def Mode.limit (op : Mode R) (d X Y : ℕ) := match op with
  | .one M => X * growth R (magnitude M) d
  | .three A B C => (X * growth R (magnitude A) d) *
      (Y * growth R (magnitude B) d) * growth R (magnitude C) d

def Mode.Fits (op : Mode R) (w d X Y : ℕ) : Prop := match op with
  | .one M => R ≤ w ∧ magnitude M ≤ w ∧ Y ≤ w ∧ X*growth R (magnitude M) d ≤ w
  | .three A B C => Caps w R d X Y (magnitude A) (magnitude B) (magnitude C)

def Mode.ticks (op : Mode R) (d : ℕ) := match op with
  | .one _ => clock R d
  | .three _ _ _ => batchClock R d

theorem Mode.tick_bound (op : Mode R) (hR : 1 < R) (d : ℕ) :
    op.ticks d ≤ batchFactor R * (d+1) * R^d := by
  cases op with
  | one M =>
    exact (clock_bound (by omega : 0 < R) d).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by unfold batchFactor; omega)))
  | three A B C => exact batchClock_bound (by omega) _

theorem Mode.Fits.inputs (h : op.Fits w d X Y) (hR : 1 < R) :
    R ≤ w ∧ X ≤ w ∧ Y ≤ w ∧ op.limit d X Y ≤ w := by
  have hr : 0 < R := by omega
  cases op with
  | one M =>
    obtain ⟨h₁, _, hy, hx⟩ := h
    exact ⟨h₁, (le_growth hr (magnitude_bound M).1 _ _).trans hx, hy, hx⟩
  | three A B C =>
    change Caps _ _ _ _ _ _ _ _ at h
    exact ⟨h.radix, (le_growth hr (magnitude_bound A).1 _ _).trans h.left,
      (le_growth hr (magnitude_bound B).1 _ _).trans h.right, h.result⟩

def Mode.exp (op : Mode R) (t u v : ℕ) := match op with
  | .one M => wordExp M M M t u v
  | .three A B C => wordExp A B C t u v

theorem Mode.exp_fits {t u v : ℕ} (op : Mode R) (hR : 1 < R) (hN : 2 ≤ N)
    (hlen : R^d ≤ N^t) (hx : X ≤ N^u) (hy : Y ≤ N^v)
    (hw : N^op.exp t u v ≤ w) : op.Fits w d X Y := by
  cases op with
  | one M =>
    have hh := (batch_caps (A := M) (B := M) (C := M) hN hR hlen hx hy hw).2.2
    exact ⟨hh.radix, hh.leftCoeff, (le_growth (by omega) (magnitude_bound M).1 _ _).trans
      hh.right, hh.left⟩
  | three A B C => exact (batch_caps (A := A) (B := B) (C := C) hN hR hlen hx hy hw).2.2

theorem rank_layout (h : Buffer s g (3*N)) : Layout s g (g+N) (g+2*N) N := by
  unfold Buffer at h
  constructor <;> first | (unfold Segment; omega) | (unfold Separate; omega)

theorem Mode.run {x y : Vec R d}
    (hR : 1 < R) (hslot : Buffer s g (3*R^d)) (hsw : s ≤ w) (hw : op.Fits w d X Y)
    (ht : Controls m d g (g+R^d) (g+2*R^d))
    (hx : Placed m g x) (hy : Placed m (g+R^d) y) (hxv : Bounded x X) (hyv : Bounded y Y) :
    ∃ n, Run I l s w op.code m n (op.ticks d) ∧ Placed n g (op.apply x y) ∧
      Bounded (op.apply x y) (op.limit d X Y) ∧ Frame 4 g (3*R^d) m n := by
  have hl := rank_layout hslot
  cases op with
  | one M =>
    obtain ⟨hr, hc, _, hv⟩ := hw
    obtain ⟨n, hrun, hplaced, hb, _, hf⟩ := transform_exact (I := I) (r := l)
      hR (by decide : 1 < 4) hsw hr hc (magnitude_bound M) hl.left hl.temp hl.lt
      ht.1 ht.2.1 ht.2.2.2 hx hxv hv
    refine ⟨n,hrun,hplaced,hb,?_⟩
    intro i hi ho
    unfold Outside at ho
    exact hf i hi (by unfold Outside; omega) (by unfold Outside; omega)
  | three A B C =>
    obtain ⟨n, hrun, hplaced, _, hb, _, hf⟩ := batch_exact (I := I) (r := l)
      hR hsw hl (magnitude_bound A) (magnitude_bound B) (magnitude_bound C)
      hw ht hx hy hxv hyv
    refine ⟨n,hrun,hplaced,hb,?_⟩
    intro i hi ho
    unfold Outside at ho
    exact hf i hi (by unfold Outside; omega) (by unfold Outside; omega)
      (by unfold Outside; omega)

end Word3.Stream
