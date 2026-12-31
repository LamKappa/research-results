import BOne.FullResult
import BOne.ScoredScan

/-! Front trial scores in the full read. The dense numerator and
the subtraction ledger use identical colours. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
open scoped Classical
namespace BOne.Seven.Certificate
open Screen Word3.Rank
variable {p m J b s : ℕ} [Fact p.Prime] (B : Certificate p m J b)

abbrev Dye (p m s : ℕ) := Paint (H p m) (E p m) (U p m) (Fin s → C p m) s

def byDot (V : B.scoreData) (a c : ℕ) (D : Seven.Data p m (a+c)) : Dye p m (a+c) :=
  let e := siteDigits p m (a+c)
  let ell := flatten p (colorBits*m) (a+c)
  let f := menu p (positionLength m (a+c)+1) 2
  let W := Score.Fixed.assigned V B.closed D e ell f
    (order p (positionLength m (a+c)+1) 2) (0,0)
  chooseTail B.book (B.Active (a+c)) D (paint e ell f W 0)
    (pointDigits p m (a+c)) (flatten p (tailBits*m) (a+c))
    (menu p (pointLength m (a+c)) 1) (order p (pointLength m (a+c)) 1) (0,0)

theorem byDot_eq (V : B.scoreData) (a c : ℕ) (D : Seven.Data p m (a+c)) :
    B.byDot V a c D = B.maps D := by
  unfold byDot
  dsimp only
  have e := Score.Fixed.assignments V B.closed D (siteDigits p m (a+c))
    (flatten p (colorBits*m) (a+c)) (menu p (positionLength m (a+c)+1) 2)
    (order p (positionLength m (a+c)+1) 2) (0,0)
  rw [e]
  rfl

def combined (V : B.scoreData) (a c : ℕ) (e : s = a+c) :
    Seven.Data p m s → Dye p m s := e.symm ▸ B.byDot V a c

theorem combined_eq (V : B.scoreData) (a c : ℕ) (e : s = a+c) (D : Seven.Data p m s) :
    B.combined V a c e D = B.maps D := by
  subst s
  exact B.byDot_eq V a c D
end BOne.Seven.Certificate

namespace BOne.Size.Plan
open Seven Layer Word3
variable {κ p m J b n w : ℕ} [Fact p.Prime] {T : Parameters κ p m J b} (A : Plan T)

def colors (n : ℕ) := T.design.combined A.score (takeBits*A.frontNo n) (leaveBits*A.frontNo n)
    (A.scored n)

theorem colors_eq (n : ℕ) (D : Data p m (A.depth n)) :
    A.colors n D = T.design.maps D := T.design.combined_eq _ _ _ _ D

def evaluate (n : ℕ) : Engine p m (A.depth n) := fun D z y =>
  let V := T.design
  let P := A.colors n D
  let q := D.request P z y
  let a := A.lead n
  let c := A.back n
  let v := sumAll V.book.encoding V.g A.dense.L A.dense.M V.cut_le a c D P q (D.field P q)
  v / (denominator A.dense.M A.dense.L (a+c):ℤ) -
    ∑ d ∈ V.Active (A.depth n), Names.gain V.g (b*A.depth n) d * (V.pane d).ledger D P q

theorem evaluate_eq (n : ℕ) : A.evaluate n = A.engine n := by
  funext D z y
  unfold evaluate
  rw [A.colors_eq]
  rfl

def runValues (n : ℕ) (x : Instance) :=
  output (A.evaluate n) n (fixedBase κ) κ order (Parameters.dimension κ n) x

theorem values (hn : A.start ≤ n) {x : Instance} (hx : Admissible x n κ w) :
    x.Answers (A.runValues n x) ∧ x.Rows (A.runValues n x) ∧
      ∀ D : Data p m (A.depth n), T.design.Reads (length p m*A.depth n) D (A.colors n D) ∧
        ∀ z y, A.evaluate n D z y = D.raw z y := by
  unfold runValues
  rw [A.evaluate_eq]
  refine ⟨A.answers hn hx,(A.original hn hx).1,fun D => ?_⟩
  rw [A.colors_eq]
  exact (A.original hn hx).2 D

end BOne.Size.Plan
