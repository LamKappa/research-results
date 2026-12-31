import BOne.OutputRows
import BOne.SlabCounts

/-! Concrete constant choices for the original lists. This is the
functional path, including the large-input cutoff. In particular the
correctness result does not need a conjecture about ranks. It uses
the direct definition of the signed layers. A separate theorem replaces
those sums with prefix-batched products when fixed tables are supplied. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
open scoped Classical
namespace BOne.Size
open Word3 Word3.Rank Word3.Carry Seven

def invSlack : ℕ := 10^84
def order : ℕ := 10^85
def digitCost : ℕ := 10^95
def flagSize : ℕ := 37116*1000000
def truncation : ℕ := 18421*1000000
def fixedBase (κ : ℕ) := radix κ digitCost

theorem constants :
    1000000000 ≤ invSlack ∧ 7*invSlack ≤ order ∧ Seven.unit ≤ digitCost ∧
    155887202 ≤ flagSize ∧ 0 < truncation ∧
    truncation*shiftBits = flagSize*betaBits := by decide

structure Parameters (κ p m J b : ℕ) [Fact p.Prime] where
  degree : 0 < κ
  size : 1000000000 ≤ digits p
  prime : 4*fixedBase κ < p
  positive : 0 < m
  group : 155887202 ≤ J
  design : Certificate p m J b

theorem parameters (κ : ℕ) (hk : 0 < κ) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∀ᶠ m : ℕ in Filter.atTop,
      Nonempty (Parameters κ p m flagSize truncation) := by
  obtain ⟨p,hp,hb,hlen⟩ := number_exists (fixedBase κ)
  let inst : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,_,_,hj,hs,hr⟩ := constants
  refine ⟨p,inst,?_⟩
  filter_upwards [eventually_certified (p:=p) (le_trans (by decide) hlen)
    (lt_of_lt_of_le (by decide) hj) hs hr, Filter.eventually_ge_atTop 1] with m ht hm
  exact ⟨⟨hk,hlen,hb,hm,hj,ht.some⟩⟩

variable {κ p m J b a n w s : ℕ} [Fact p.Prime]

namespace Parameters
variable (T : Parameters κ p m J b)
theorem base_pos : 2 ≤ fixedBase κ :=
  radix_ge κ ((show 0 < Seven.unit by decide).trans_le constants.2.2.1)

def dimension (κ n : ℕ) := places (fixedBase κ) κ n
def cutoff (κ p m a : ℕ) := threshold p κ m a invSlack order

include T in
theorem input {x : Instance} (ha : 0 < a) (hn : cutoff κ p m a ≤ n)
    (hx : Admissible x n κ w) :
    Input x p m (blocks p m a invSlack n) invSlack n order (fixedBase κ) κ (dimension κ n) w :=
  prepared T.size base_pos T.prime T.degree constants.1 constants.2.1 T.positive ha hn hx

def groupsOnly (s : ℕ) : Engine p m s := fun D z y =>
  let P := T.design.maps D
  let v := D.request P z y
  let Y := D.vector P (D.field P v)
  (T.design.book.encoding.blocks s).names.folded T.design.g (b*s) Y v -
    (∑ d ∈ T.design.Active s,
      Names.gain T.design.g (b*s) d * (T.design.pane d).ledger D P v)

theorem groups_exact (hs : 0 < s) : Exact (T.groupsOnly s) :=
  fun D z y => T.design.restore hs D (T.design.maps D) z y

def directResult (a n : ℕ) (x : Instance) :=
  output (T.groupsOnly (blocks p m a invSlack n)) n (fixedBase κ) κ order (dimension κ n) x

theorem direct_rows (ha : 0 < a) (hn : cutoff κ p m a ≤ n)
    {x : Instance} (hx : Admissible x n κ w) : x.Rows (T.directResult a n x) := by
  have h := T.input ha hn hx
  exact h.rows (T.groups_exact h.size.spos)

end Parameters

theorem all_large_lists (κ : ℕ) (hκ : 0 < κ) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ m : ℕ, ∃ T : Parameters κ p m flagSize truncation,
      ∀ a : ℕ, 0 < a →
        ∀ n : ℕ, Parameters.cutoff κ p m a ≤ n →
          ∀ w (x : Instance), Admissible x n κ w → x.Rows (T.directResult a n x) := by
  obtain ⟨p,hp,he⟩ := parameters κ hκ
  obtain ⟨m,⟨T⟩⟩ := he.exists
  exact ⟨p,hp,m,T,fun _ ha _ hn _ _ hx => T.direct_rows ha hn hx⟩

end BOne.Size
