import RP.SF167.MatrixGrid
import RP.SF167.Wire
namespace R67
open Finset

namespace Orders
def gridBits (m U b : ℕ) := b+m+250+widthOf U+137

theorem sheet_bits (V E : Type) [Fintype V] [Fintype E] {d b : ℕ} (h : d ≤ 2^b) :
    sheet V E d * layer ≤ 2^gridBits (Fintype.card E) (gridMax V E) b := by
  unfold gridBits
  simp only [pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ h)
    (by decide : 211644244534375*rateDen ≤ 2^250)) ((width_iff ..).mp le_rfl)) (by decide : layer ≤ 2^137)
end Orders


namespace Input.Instance
theorem max_value {n : ℕ} (a : Instance n) :
    8*(refundCap*(1+a.core.bill univ)) ≤ 2^(a.numBits+a.edges.length+45) := by
  have hp : (1:ℚ) ≤ 2^(a.numBits+a.edges.length) := one_le_pow₀ (by norm_num)
  rw [pow_add _ _ 45,refundCap]
  linarith only [a.bill_bound,hp]
end Input.Instance
namespace Matrix
variable {X : Type}
theorem Small.fits {B : ℚ} {d r s : ℕ} {f : Form X} (h : Small d B f)
    (hd : 0 < d) (hd' : d ≤ 2^r) (hb : B ≤ (2:ℚ)^s) : f.fits (s+r) :=
  ⟨h.base.fits hd hd' hb, fun _ ht => (h.terms _ ht).fits hd hd' hb⟩

variable {E D : Type}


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
  a.numBits+a.denBits+2*a.edges.length+432+widthOf (gridMax a.Point a.ID)

theorem table_bits : (program a).fits (codeLimit a) := by
  have h := Solver.numerics a.core a.denom_pos a.grid_price
  have hs := h.fits (Orders.sheet_pos _ _ a.denom_pos)
    (Orders.sheet_bits _ _ a.denom_bound) a.max_value
  apply Matrix.Problem.raise hs
  unfold codeLimit Orders.gridBits
  rw [Fintype.card_fin]
  ring_nf
  exact le_rfl

def peak (m d : ℕ) := m*(2*(m+d))+1

def bitLimit :=
  a.numBits+a.denBits+2*a.edges.length+432+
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
end R67

namespace R67.Input.Sparse
theorem bit_size : ∃ c : ℕ, ∀ {k} (b : Instance k),
    (encode b).length ≤ Wire.volume b.edges.length b.needs.length depth (bitLimit b)
        (extent b^2) (c*extent b^2) := by
  obtain ⟨c,h⟩ := printed
  exact ⟨c,fun b => Wire.table_size (all_coefficients b) (Matrix.output_limit b.core)
    (shape b).2 (objective_size b) (h b).1⟩
end R67.Input.Sparse
