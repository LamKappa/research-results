import Word3.Partition
import Word3.ZeroTerminal

/-! Specialize finite terminal arrays to actual signed input digits.
These definitions specify the readout contract of the batched product.
They are not an instruction for summing over every candidate pair. -/
namespace Word3.Cell
open Carry Grouped Accounting Word3.Zero
variable {x : Instance} {b m d p K : ℕ}

def src (d b m : ℕ) (a : ℤ) : Digits (d+1) :=
  fun i => ↑(digit b (shifted m a) i.val)

def tgt (b m : ℕ) (c : ℤ) (q : Pattern d) : Digits (d+1) :=
  fun i => ↑(digit b (shifted (2*m) c) i.val) +
    ↑b * ↑(atPos q (i.val+1)) - ↑(atPos q i.val)

def err (b m : ℕ) (c : ℤ) (q : Pattern d) (r : Pair) :=
  discrepancy (src d b m) (src d b m) (tgt b m c q) r

theorem err_at (c : ℤ) (q : Pattern d) (r : Pair) (i : Fin (d+1)) :
    err b m c q r i =
      delta b (shifted m r.1) (shifted m r.2) (shifted (2*m) c) q i.val := by
  simp only [err, discrepancy, errors, src, tgt, delta]
  omega

theorem err_bound (hb : 0 < b) (c : ℤ) (q : Pattern d) (r : Pair) (i : Fin (d+1)) :
    (err b m c q r i).natAbs ≤ 2*b-1 := by
  rw [err_at]
  exact delta_bound hb _ _ _ _ _

theorem good_iff (hb : 0 < b) (hp : 4*b < p) (c : ℤ) (q : Pattern d) (r : Pair) :
    good b m c q r ↔ residues p (err b m c q r) = 0 := by
  rw [← score_eq_zero_iff_residues (show 2*(2*b-1) < p by omega)
    (err_bound (m := m) hb c q r), score_eq_zero_iff]
  unfold good Exact
  simp only [err_at]
  exact ⟨fun h i => h i.val (Nat.le_of_lt_succ i.isLt),
    fun h i hi => h ⟨i,Nat.lt_succ_of_le hi⟩⟩

def readSpec (b m J : ℕ) (d : ℕ) (r : Finset Pair) (f g : ℤ → ℤ) : Rows :=
  rowsSpec J (expandedRead r (src d b m) (src d b m) f g)

structure Tables where
  unit : Rows
  count : Rows
  signed : Rows

def channel {l : ℕ} (v : Fin l → ℤ) := mass v (fun _ => 1)

def required (x : Instance) (d b m K : ℕ) (r : Finset Pair) : Tables where
  unit := readSpec b m (2*K) d r (fun _ => 1) (fun _ => 1)
  count := readSpec b m K d r (channel x.A) (channel x.B)
  signed := readSpec b m K d r (mass x.A x.f) (mass x.B x.g)

def extract (b m K : ℕ) (c : ℤ) (q : Pattern d) (u : Tables) : ℤ × ℤ :=
  (evalRows (2*b-1) K (tgt b m c q) u.unit u.count u.signed).value

theorem extract_eq (x : Instance) (hb : 0 < b) (hp : 4*b < p) (c : ℤ)
    (q : Pattern d) (r : Finset Pair) (u : Tables)
    (cap : (r.image fun i => residues p (err b m c q i)).card ≤ K)
    (ht : u = required x d b m K r) :
    extract b m K c q u =
      (accepted b m c q r (countWeight x), accepted b m c q r (valueWeight x)) := by
  subst u
  unfold extract
  have he : ∀ i ∈ r, ∀ l, (err b m c q i l).natAbs ≤ 2*b-1 :=
    fun i _ => err_bound hb c q i
  have res := evalRows_value (p := p) (D := 2*b-1) (d := d+1) (K := K)
      (r := r) (x := src d b m) (y := src d b m) (z := tgt b m c q)
      (f := channel x.A) (g := channel x.B) (a := mass x.A x.f) (b := mass x.B x.g)
      (by omega) he cap rfl rfl rfl
  simp only [accepted, good_iff hb hp]
  exact res

end Word3.Cell
