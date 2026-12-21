import Word3.RankLine
import Word3.RankCellRun

/-! Placement contract for a carry. Fields describe the intended physical
state, and are never arguments read by the instruction tree. The existing
projection subprogram runs beyond all inputs and the live shift matrix.
The ID and representative spans are each three arrays of capacity n. -/

namespace Word3.Rank.Deploy
open Word3.Ram Carry FieldRam Collision Grouped
variable {p k : ℕ} [hp : Fact p.Prime]

structure Job (p k : ℕ) where
  x : Instance
  n : ℕ
  κ : ℕ
  g : ℕ
  b : ℕ
  d : ℕ
  q : Pattern d
  h : ℕ
  l : ℕ
  t : ℕ
  ell : ℕ
  size : ℕ
  blocks : ℕ

namespace Job
variable (J : Job p k)

abbrev dim := J.d+1
abbrev total := Raw.total J.x
abbrev D := signedData p J.x J.b (J.n^J.κ) J.q
abbrev all := Raw.allVectors p J.b (J.n^J.κ) J.x J.q
abbrev O := output k J.n
abbrev M := matrix k J.n J.x
abbrev B := scratch k J.n J.x J.size
abbrev H := height p J.dim (2*k)
abbrev power := p^(J.h+J.l+J.t)
abbrev digits := J.B + ApplyRam.source p J.dim (2*k)
abbrev rows := J.B + ApplyRam.output p J.dim (2*k) J.total
abbrev ids := J.B + ApplyRam.words p J.dim (2*k) J.total + Raw.slot p (2*k) + 1
abbrev positions := J.ids + 3*J.n
abbrev tmp := J.positions + 3*J.n
abbrev shared : Partition.Shared := ⟨J.rows,J.total,J.tmp⟩

def Given (m : Store) : Prop :=
  Input m J.x J.n k J.h J.l J.t J.ell J.size J.q ∧ m (header k+19) = J.blocks

def machine (s w : ℕ) : Device := ⟨J.x.tape J.n,inputWords J.n,s,w⟩

structure Valid : Prop where
  admissible : Admissible J.x J.n J.κ J.g
  base : 2 ≤ J.b
  prime : 4*J.b < p
  count : Raw.Count J.b (4*J.n^J.κ) J.d
  rank : 0 < k

structure Fits (s w : ℕ) : Prop where
  space : J.tmp ≤ s
  width : s ≤ w
  raw : (J.n+2)^Raw.wordFactor p J.b J.κ (2*k) ≤ w
  pwidth : p ≤ w
  label : J.power ≤ w

structure Saved (m : Store) : Prop where
  n : m (header k+15) = J.n
  a : m (header k+16) = J.x.a
  b : m (header k+17) = J.x.b
  c : m (header k+18) = J.x.c
  dim : m (header k+11) = J.dim
  origin : m (header k+20) = J.B
  ids : m (header k+21) = J.ids
  positions : m (header k+22) = J.positions
  base : m (header k+23) = J.O
  height : m (header k+27) = J.H
  high : m (header k+28) = J.O
  middle : m (header k+29) = ↑(J.O+J.total)
  tail : m (header k+30) = ↑(J.O+2*J.total)
  flags : m (header k+31) = ↑(J.O+3*J.total)
  total : m (header k+32) = J.total

structure Directory (m : Store) : Prop where
  rows : m 22 = J.rows
  stride : m 23 = J.total
  scratch : m 24 = J.tmp
  aID : m 25 = J.ids
  aPos : m 26 = J.positions
  aCount : m 27 = ↑(primaries J.x.A).length
  bID : m 28 = ↑(J.ids+J.n)
  bPos : m 29 = ↑(J.positions+J.n)
  bCount : m 30 = ↑(primaries J.x.B).length
  cID : m 31 = ↑(J.ids+2*J.n)
  cPos : m 32 = ↑(J.positions+2*J.n)
  cCount : m 33 = ↑(primaries J.x.C).length
  dimension : m 45 = J.dim
  digits : m 49 = J.digits

structure Tables (m : Store) : Prop where
  values : BatchRam.MatrixData m J.digits J.all
  projections : ∀ j : Fin J.H, ∀ i : Fin J.total,
    m (J.rows+j.val*J.total+i.val) =
      ↑((menu p J.dim (2*k) (atRow p J.dim (2*k) j.val)) (J.all i)).val

theorem field_order :
    60+2*k ≤ header k + k ∧ header k + 63 < reps k ∧ reps k ≤ J.O ∧ J.O ≤ J.M ∧
      J.M ≤ J.B ∧ J.B+rawSize p J.d k J.x ≤ J.ids ∧ J.ids ≤ J.positions ∧ J.positions ≤ J.tmp := by
  have h := scratch_bounds k J.n J.size J.x
  have hr : J.B+rawSize p J.d k J.x ≤ J.ids := by
    unfold ids rawSize Raw.fullSpace dim total
    omega
  refine ⟨by unfold header;omega,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,hr,
    Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem arrays :
    J.B ≤ J.digits ∧ J.digits + J.total*J.dim = J.rows ∧
      J.rows + J.H*J.total ≤ J.ids := by
  refine ⟨Nat.le_add_right _ _,?_,?_⟩
  · unfold digits rows ApplyRam.output
    rw [Nat.add_assoc]
  · unfold rows ids ApplyRam.words H
    omega

omit hp in
theorem size_rows (v : J.Valid) : J.total ≤ 3*J.n := Raw.total_le v.admissible

theorem hlow : 60+k ≤ J.O := le_trans
    (by unfold reps;omega : 60+k ≤ reps k) J.field_order.2.2.1

omit hp in
theorem matrix_layout : J.M = J.O+4*J.total := rfl
omit hp in
theorem scratch_layout : J.B = J.M+J.size := rfl

end Job
end Word3.Rank.Deploy
