import Word3.Signals

/-! Three arrays and a fourth, fully informed auxiliary leg. -/
noncomputable section
namespace Word3.Format
open OAI.LinearAlgebra.MatrixExponent.Spectral
open scoped Classical
variable {F Y : Type} [Field F] [Fintype Y] {w : Size}

abbrev AC (i : Index w) := i.1.1.1.1.1
abbrev AB (i : Index w) := i.1.1.1.1.2
abbrev CB (i : Index w) := i.1.1.1.2
abbrev AA (i : Index w) := i.1.1.2
abbrev CC (i : Index w) := i.1.2
abbrev BB (i : Index w) := i.2

structure Four (F Y : Type) (w : Size) where
  left : Y → Fin w.ac → Fin w.ab → Fin w.a → F
  out : Y → Fin w.ac → Fin w.cb → Fin w.c → F
  right : Y → Fin w.ab → Fin w.cb → Fin w.b → F
  coeff : Index w → F

def Four.value (T : Four F Y w) (x : Fin 3 → Y) : F :=
  ∑ i : Index w, T.left (x 0) (AC i) (AB i) (AA i) *
    T.out (x 1) (AC i) (CB i) (CC i) * T.right (x 2) (AB i) (CB i) (BB i) * T.coeff i

def Four.localMap (T : Four F Y w) (a : Fin 3) (x : Y) (i : Index w) : F :=
  ![T.left x (AC i) (AB i) (AA i),T.out x (AC i) (CB i) (CC i),
    T.right x (AB i) (CB i) (BB i)] a

theorem view_aux (i : Index w) : view w aux i = i := by
  simp [view, combine, three, two, aux, Raw.port]

omit [Fintype Y] in
theorem Four.leg (T : Four F Y w) (x : Fin 3 → Y) (i : Index w) :
    T.left (x 0) (AC i) (AB i) (AA i) *
      T.out (x 1) (AC i) (CB i) (CC i) * T.right (x 2) (AB i) (CB i) (BB i) =
       ∏ j, T.localMap j (x j) (view w (main j) i) := by
  simp [Fin.prod_univ_succ, localMap, AC, AB, AA, CB, CC, BB, view, combine, main,
    three, two, Raw.port, mul_assoc]

theorem Four.fits {m e : ℕ} (T : Four F Y w) (h : Fits w m e) :
    Tensor.pad Unit (Tensor.array T.value) ≤ resources F m e := by
  refine (recognize T.value (view w) T.localMap T.coeff ?_).trans (fits_view h)
  intro x
  unfold value
  apply Finset.sum_congr rfl
  intro i _
  rw [view_aux, leg]

end Word3.Format
