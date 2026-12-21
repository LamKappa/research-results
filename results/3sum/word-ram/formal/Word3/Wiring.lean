import Word3.Dimensions
import Word3.Post

/-! The finite row incidences of a certified block instantiate the
rational weighted tensor. The same table handles every translation
and every candidate for the later rows. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 5000
namespace Word3.Wiring
open Orbit Dims Blocks Contraction Transform

variable {p k d r a : ℕ} [Fact p.Prime]

abbrev Rad (p k a : ℕ) := Core.radix (16*k) (extra p k) a
abbrev Q (k : ℕ) := Banks.tags (130560*k) (39328*k)
abbrev N (k : ℕ) := Banks.maps (130560*k) (39328*k)
abbrev Matrices (p k a : ℕ) [NeZero p] :=
  SquareOf (Head p k) (BandFreq p k) (Label k) (Leaf p k)
    (Rest p k) (Full p k) a (Rad p k a)

def Works {b : Fixed p k} (L : Serial p b) (P : Matrices p k a) :=
  P.Valid (Table.lift (entry (digitKernel p k) (Q k) (kernel L)))

theorem build (prices : Geom.AdmitsPrices ℚ) (hp4 : 4 < p) (b : Fixed p k) (hb : Certified p b) :
    ∃ L : Serial p b, ∃ a : ℕ, 0 < a ∧ ∃ P : Matrices p k a, Works L P := by
  obtain ⟨L⟩ := serial_exists hb
  exact ⟨L,Core.realize prices (digitKernel p k) (Q k) (kernel L) (dims hp4 k)⟩

theorem radix_lower {k a : ℕ} (ha : 0 < a) (p : ℕ) : 1 < Rad p k a := by
  apply Nat.one_lt_pow _ (by decide)
  unfold Format.width
  exact Nat.mul_ne_zero (by omega) ha.ne'

end Word3.Wiring
