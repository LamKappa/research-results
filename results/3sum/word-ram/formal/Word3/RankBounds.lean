import Word3.RankHeaderRead

namespace Word3.Rank.Deploy.Job
open Word3.Ram Carry FieldRam
variable {p k s w : ℕ} [hp : Fact p.Prime] {J : Job p k}

structure Regions (J : Job p k) (s w : ℕ) : Prop where
  low : 60+k ≤ header k
  headerEnd : header k+63 < reps k
  re : reps k+3*J.n = J.O
  full : J.O+4*J.total = J.M
  matrixEnd : J.M + J.size = J.B
  rawEnd : J.B+rawSize p J.d k J.x ≤ J.ids
  beforeDigits : J.B+17 ≤ J.digits
  digitsEnd : J.digits + J.total*J.dim = J.rows
  rowEnd : J.rows + J.H*J.total ≤ J.ids
  idEnd : J.ids+3*J.n = J.positions
  posEnd : J.positions+3*J.n = J.tmp
  boundary : J.tmp ≤ s
  short : s ≤ w
  rawLength : J.total ≤ 3*J.n
  dim : 1 ≤ J.dim
  height : J.H ≤ FieldRam.space p J.dim (2*k)
  digitsAddr : J.digits = J.B+FieldRam.space p J.dim (2*k)+1
  relativeEnd : J.B+ApplyRam.words p J.dim (2*k) J.total + Raw.slot p (2*k) + 1 = J.ids
  dimension : J.dim ≤ FieldRam.space p J.dim (2*k)

theorem Fits.regions (h : J.Fits s w) (v : J.Valid) : J.Regions s w := by
  have hp' : 0 < J.H := Nat.pow_pos (Nat.pow_pos hp.out.pos)
  have hd : 17 ≤ dest p (2*k) := (ApplyRam.pointer_layout p (2*k)).1.trans (ApplyRam.pointer_layout p (2*k)).2.le
  have hs : 17 ≤ FieldRam.space p J.dim (2*k) := hd.trans (Nat.le_add_right _ _)
  have he : J.B+17 ≤ J.digits :=
    Nat.add_le_add_left (hs.trans (Nat.le_succ _)) _
  refine ⟨(scratch_bounds k J.n J.size J.x).1,J.field_order.2.1,rfl,rfl,rfl,
    J.field_order.2.2.2.2.2.1,he,J.arrays.2.1,J.arrays.2.2,rfl,rfl,
    h.space,h.width,J.size_rows v,Nat.succ_pos _,ApplyRam.height_le _ (Nat.succ_pos _),
    Nat.add_assoc _ _ _ |>.symm,rfl,?_⟩
  exact (Nat.le_mul_of_pos_left _ hp').trans (Nat.le_add_left _ _)

theorem Regions.order (h : J.Regions s w) :
    60+k ≤ header k ∧ header k + 63 < reps k ∧ reps k ≤ J.O ∧ J.O ≤ J.M ∧
    J.M ≤ J.B ∧ J.B+17 ≤ J.digits ∧ J.digits ≤ J.rows ∧ J.rows ≤ J.ids ∧
    J.ids ≤ J.positions ∧ J.positions ≤ J.tmp ∧ J.tmp ≤ s ∧ s ≤ w := by
  cases h
  omega

theorem Regions.first (h : J.Regions s w) : 60+k < J.B := by have := h.order;omega

theorem Regions.external (h : J.Regions s w) : inputWords J.n ≤ w := by
  have hi := h.idEnd
  have hj := h.posEnd
  have := h.order
  unfold inputWords
  omega

end Word3.Rank.Deploy.Job
