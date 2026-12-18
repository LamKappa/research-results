import RP.SF85.BitSize

/-! End-to-end coefficient bound for the very LP paired with the sparse solver. -/
namespace R85
open Finset

namespace Matrix
variable {X : Type}
def Form.fits (b : ℕ) (f : Form X) :=
  Fits b f.base ∧ ∀ t ∈ f.terms, Fits b t.2

theorem Small.fits {B : ℚ} {d r s : ℕ} {f : Form X} (h : Small d B f)
    (hd : 0 < d) (hd' : d ≤ 2^r) (hb : B ≤ (2:ℚ)^s) : f.fits (s+r) :=
  ⟨h.base.fits hd hd' hb, fun _ ht => (h.terms _ ht).fits hd hd' hb⟩

variable {E D : Type}

def Problem.fits (b : ℕ) (p : Problem E D) :=
  p.minimize.fits b ∧ ∀ l ∈ p.rows, l.left.fits b ∧ l.right.fits b

theorem Shape.fits {B : ℚ} {d r s : ℕ} {p : Problem E D} (h : Shape d B p)
    (hd : 0 < d) (hd' : d ≤ 2^r) (hb : B ≤ (2:ℚ)^s) : p.fits (s+r) :=
  ⟨h.minimize.fits hd hd' hb,fun _ hl => by
    obtain ⟨e,hp,he,h1,h2⟩ := h.rows _ hl
    exact ⟨h1.fits hp (he.trans hd') hb,h2.fits hp (he.trans hd') hb⟩⟩

theorem Problem.raise {p : Problem E D} {b c : ℕ} (h : p.fits b) (he : b ≤ c) : p.fits c := by
  have h1 : 2^b ≤ 2^c := Nat.pow_le_pow_right (by decide) he
  have lift {x} (h : Fits b x) : Fits c x := ⟨h.1.trans h1,h.2.trans h1⟩
  have inc {f : Form (Id E D)} (h : f.fits b) : f.fits c :=
    ⟨lift h.1,fun _ ht => lift (h.2 _ ht)⟩
  exact ⟨inc h.1,fun _ hl => ⟨inc (h.2 _ hl).1,inc (h.2 _ hl).2⟩⟩
end Matrix

namespace Input.Sparse
variable {n : ℕ} (a : Instance n)

def codeLimit :=
  a.numBits+a.denBits+2*a.edges.length+207+widthOf (gridMax a.Point a.ID)

theorem table_bits : (program a).fits (codeLimit a) := by
  have h := Solver.numerics a.core a.denom_pos a.grid_price
  have hs := h.fits (Orders.sheet_pos _ _ a.denom_pos)
    (Orders.sheet_bits _ _ a.denom_bound) a.constant_bound
  apply Matrix.Problem.raise hs
  unfold codeLimit Orders.gridBits
  rw [Fintype.card_fin]
  ring_nf
  exact le_rfl

def peak (m d : ℕ) := m*(2*(m+d))+1

def bitLimit :=
  a.numBits+a.denBits+2*a.edges.length+207+
    widthOf (peak a.edges.length a.needs.length)

theorem all_coefficients : (program a).fits (bitLimit a) := by
  have h : gridMax a.Point a.ID ≤ peak a.edges.length a.needs.length := by
    unfold gridMax Net.letterBound peak
    rw [Fintype.card_fin]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ a.point_count)
  have h1 := (width_iff _ _).mpr (h.trans ((width_iff ..).mp le_rfl))
  exact Matrix.Problem.raise (table_bits a)
    (Nat.add_le_add_left h1 _)

theorem original_costs (H : Finset a.ID) :
    Fits (a.numBits+a.edges.length+a.denBits) (a.graph.bill H) := by
  have hb : a.core.bill H ≤ (2:ℚ)^(a.numBits+a.edges.length) :=
    (a.core.bill_mono (subset_univ _)).trans a.bill_bound
  exact (Narrow.from_nn (OnGrid.sum H (fun i _ => a.grid_price i)) (a.core.bill_nn H) hb).fits
    a.denom_pos a.denom_bound le_rfl

end Input.Sparse
end R85
