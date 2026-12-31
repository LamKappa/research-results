import BOne.AllInputs
import BOne.PlannedRead
import BOne.ScoreSize

/-! §6--10. Fix both matrices before seeing n. Use one stride for the two
different prefix schedules. Correctness here concerns the values of
the resulting integer expressions. The table-existence implication and
the separate issue of instruction costs are kept visible. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
open scoped Classical
namespace BOne.Size
open Word3 Seven
variable {κ p m J b n w : ℕ} [Fact p.Prime]

structure Plan (T : Parameters κ p m J b) where
  dense : T.design.Tables
  score : T.design.scoreData

namespace Parameters
variable (T : Parameters κ p m J b)

theorem plan (h : T.design.Rectangular) : Nonempty (Plan T) := by
  obtain ⟨D⟩ := T.design.obtain_tables T.group (T.design.strict_rank h)
  exact ⟨⟨D,T.design.exists_scorer.some⟩⟩
end Parameters

namespace Plan
open Parameters
variable {T : Parameters κ p m J b} (A : Plan T)

def stride := J*(rankBits*scoreBits*A.dense.power)
def start := cutoff κ p m A.stride
def copies (n : ℕ) := Nat.clog ((largest p m A.stride)^invSlack) (n^(invSlack+1))
def tileNo (n : ℕ) := scoreBits*A.copies n
def frontNo (n : ℕ) := J*(rankBits*A.dense.power*A.copies n)
def lead (n : ℕ) := prefixGroups (A.tileNo n)
def back (n : ℕ) := suffixGroups (A.tileNo n)
def depth (n : ℕ) := A.dense.depth (A.lead n) (A.back n)

theorem stride_pos : 0 < A.stride :=
  Nat.mul_pos T.design.posJ (Nat.mul_pos (by decide) A.dense.hp)

theorem aligned (n : ℕ) :
    A.depth n = blocks p m A.stride invSlack n := by
  change J*(groups (A.tileNo n)*A.dense.power) = A.stride * A.copies n
  rw [groups_eq,tileNo,stride]
  ring

theorem scored (n : ℕ) :
    A.depth n = takeBits*A.frontNo n + leaveBits*A.frontNo n := by
  rw [(split_powers 0 (A.frontNo n)).2.2,A.aligned]
  change A.stride * A.copies n = _
  unfold stride frontNo
  ring

theorem ready (hn : A.start ≤ n) {x : Instance} (hx : Admissible x n κ w) :
    Input x p m (A.depth n) invSlack n order (fixedBase κ) κ (dimension κ n) w := by
  rw [A.aligned]
  exact T.input A.stride_pos hn hx

def engine (n : ℕ) : Engine p m (A.depth n) := A.dense.output (A.lead n) (A.back n)

theorem positive (h : Fits p m (A.depth n) invSlack n) : 0 < A.lead n + A.back n :=
  Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left h.spos)

theorem exact (h : Fits p m (A.depth n) invSlack n) : Exact (A.engine n) :=
  A.dense.correct _ _ (A.positive h)

def result (n : ℕ) (x : Instance) :=
  output (A.engine n) n (fixedBase κ) κ order (dimension κ n) x

theorem answers (hn : A.start ≤ n) {x : Instance} (hx : Admissible x n κ w) :
    x.Answers (A.result n x) :=
  (A.ready hn hx).answers (A.exact (A.ready hn hx).size)

theorem original (hn : A.start ≤ n) {x : Instance} (hx : Admissible x n κ w) :
    x.Rows (A.result n x) ∧
      ∀ D : Data p m (A.depth n),
        T.design.Reads (length p m*A.depth n) D (T.design.maps D) ∧
        ∀ z y, A.engine n D z y = D.raw z y :=
  ⟨(A.answers hn hx).rows,A.dense.simultaneous (le_trans (by decide) T.size) T.positive _ _
    (A.positive (A.ready hn hx).size)⟩

theorem front_capacity (n : ℕ) :
    let s := A.depth n
    let K := length p m*s
    let X := Fintype.card (Score.Column T.design.L)
    let R := Fintype.card (ScoreRow p m)
    let batches := R^(takeBits*A.frontNo n)
    let suffixSize := volume scoreBits (length p m) ^ (leaveBits*A.frontNo n)
    X^s ≤ volume memBits K ∧ suffixSize ≤ volume memBits K ∧
      batches*X^s ≤ volume timeBits K ∧ batches*suffixSize ≤ volume timeBits K ∧
      R^s ≤ volume timeBits K := by
  have hp : 400000000 ≤ digits p := le_trans (by decide) T.size
  rw [A.scored,(split_powers 0 (A.frontNo n)).2.2]
  exact front_budget (T.design.column_size hp) (score_size hp _) _

theorem main_capacity (n : ℕ) :
    let s := A.depth n
    let k := length p m * s
    let x := XCount p m s
    let z := QueryCount p m s
    let f := FCount p m s
    let a := leads p m J A.dense.power (A.tileNo n)
    let c := Seven.rest p m J A.dense.power (A.tileNo n)
    c*f ≤ volume (memBits+1) k ∧
    a*(c*f) ≤ volume (timeBits+1) k ∧
    a*x*f ≤ volume (timeBits+1) k ∧
    a*z ≤ volume timeBits k ∧ x ≤ c :=
  tile (le_trans (by decide) T.size) m J A.dense.power (A.tileNo n)

end Plan
end BOne.Size
