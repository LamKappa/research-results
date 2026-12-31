import BOne.Format
import BOne.ActualBound
import BOne.Assemble

/-! A single input-independent rank table and frequency transform.
Once they have been fixed the shift choices use the actual list of
trial rows. This file concerns the values and cardinalities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192
open scoped Classical
namespace BOne.Seven
open Word3.Transform BOne.Flag Screen BOne.Layer

abbrev Fr (p m : ℕ) := Fin (tailBits*m) → Fin (Word3.Transform.width p)
def tailKernel (p m : ℕ) [Fact p.Prime] :
    Kernel (C p m) (Fr p m) (·+·) :=
  (primeAxis p).power (Fin (tailBits*m))

namespace Certificate
variable {p m J b : ℕ} [Fact p.Prime] (B : Certificate p m J b)

include B in
theorem cut_le : b ≤ J := by
  have h := B.ratio
  unfold shiftBits betaBits at h;omega

abbrev RankMatrix (u : ℕ) :=
  Matrix (H p m) (E p m) (U p m) B.Origin (Chunk J (length p m))
    J b u ((radix p m J)^u)

structure Tables where
  power : ℕ
  hp : 0 < power
  M : B.RankMatrix power
  exactM : M.Valid (Word3.Table.lift B.array)
  L : Integral (tailKernel p m)

/-- This implication isolates the external input from all remaining
preparation. The first branch uses no characteristic-specific lifting. -/
theorem obtain_tables (hj : 155887202 ≤ J)
    (hr : OAI.LinearAlgebra.SpectralBooks.asymptoticRank B.array < (radix p m J:ℝ)) :
    Nonempty B.Tables := by
  obtain ⟨r,hk,M,hM⟩ := B.fixed hj hr
  exact ⟨⟨r,hk,M,hM,(integral_exists _).some⟩⟩

namespace Tables
variable {B} (S : B.Tables)

def depth (a c : ℕ) := J*((a+c)*S.power)
def scaledResult (a c : ℕ) (D : Data p m (S.depth a c)) (z : SiteAxis p m (S.depth a c))
    (y : Fin (S.depth a c) → H p m) : ℤ :=
  let P := B.maps D
  let q := D.request P z y
  sumAll B.book.encoding B.g S.L S.M B.cut_le a c D P q (D.field P q)

def output (a c : ℕ) (D : Data p m (S.depth a c)) (z : SiteAxis p m (S.depth a c))
    (y : Fin (S.depth a c) → H p m) : ℤ :=
  let P := B.maps D
  let q := D.request P z y
  S.scaledResult a c D z y / (denominator S.M S.L (a+c):ℤ) -
    ∑ d ∈ B.Active (S.depth a c),
      Names.gain B.g (b*S.depth a c) d * (B.pane d).ledger D P q

theorem depth_pos {a c : ℕ} (h : 0 < a+c) : 0 < S.depth a c :=
  Nat.mul_pos B.posJ (Nat.mul_pos h S.hp)

theorem correct (a c : ℕ) (h : 0 < a+c) (D : Data p m (S.depth a c))
    (z : SiteAxis p m (S.depth a c)) (y : Fin (S.depth a c) → H p m) :
    S.output a c D z y = D.raw z y := by
  have hv : S.M.Valid (Word3.Table.lift (Round.coeffs B.book.encoding B.g)) := S.exactM
  exact Layer.cell (a:=a) (c:=c) B.book.encoding B.g S.L S.M B.cut_le D (B.maps D)
    hv (Nat.mul_pos B.posb (S.depth_pos h)) B.book.windows z y

theorem simultaneous (hp : 400000000 ≤ digits p) (hm : 0 < m)
    (a c : ℕ) (h : 0 < a+c) (D : Data p m (S.depth a c)) :
    B.Reads (length p m*S.depth a c) D (B.maps D) ∧
      ∀ z y, S.output a c D z y = D.raw z y :=
  ⟨B.reads hp hm (S.depth_pos h) D, S.correct a c h D⟩
end Tables
end Certificate
end BOne.Seven
