import DD.Tile.Coords
namespace DD.Tile
open Kind
theorem partitions (j : ℕ) : 0 ≤ low j ∧ low j ≤ roof j ∧ roof j ≤ 7/10 := by
  by_cases h : j < 6
  · have c : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Tile.low,roof,aperture]
  · norm_num [low,roof,h]

theorem edges (j : ℕ) : 0 ≤ Job.loEdge j ∧ Job.loEdge j ≤ 1 := by
  match j with
  | 0 | 1 | 2 | 3 | _+4 => norm_num [Job.loEdge]

namespace Signal
open Term Page
variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}

namespace Measured
variable (m : Measured a b)
include m

theorem q_bounds : 0 ≤ b.q ∧ b.q ≤ b.t := by
  have p := partitions a.panel
  have ht := m.toLegal.r0.trans m.toLegal.rt
  have nn : (0:ℝ) ≤ low a.panel := by exact_mod_cast p.1
  have hi : (roof a.panel:ℝ) ≤ 1 := by
    exact_mod_cast p.2.2.trans (by norm_num : (7/10:ℚ) ≤ 1)
  exact ⟨(mul_nonneg nn ht).trans m.lowBound,
    m.highBound.trans (mul_le_of_le_one_left ht hi)⟩

theorem edge_bounds : 0 ≤ a.low b ∧ a.low b ≤ b.r ∧ 0 ≤ a.high b := by
  have q0 : (0:ℝ) ≤ Job.loEdge a.digit := by exact_mod_cast (edges a.digit).1
  have q1 : (Job.loEdge a.digit:ℝ) ≤ 1 := by exact_mod_cast (edges a.digit).2
  have h0 : (0:ℝ) ≤ Job.loEdge (a.digit+1) := by exact_mod_cast (edges (a.digit+1)).1
  exact ⟨mul_nonneg q0 m.toLegal.r0,mul_le_of_le_one_left m.toLegal.r0 q1,
    mul_nonneg h0 m.toLegal.r0⟩

theorem clean (h : ¬a.lo) : b.q = 0 := by
  have e : a.panel = 6 := ite_eq_right h
  have z := m.highBound
  simp only [e,roof,lt_self_iff_false,ite_false,Rat.cast_zero,zero_mul] at z
  exact le_antisymm z m.q_bounds.1

theorem endRange : 0 ≤ a.earlyEnd b ∧ a.earlyEnd b ≤ b.t ∧
    0 ≤ a.lateEnd b ∧ a.lateEnd b ≤ b.t := by
  have p := partitions a.panel
  have ht := m.toLegal.r0.trans m.toLegal.rt
  have nn : (0:ℝ) ≤ low a.panel := by exact_mod_cast p.1
  have hi : (roof a.panel:ℝ) ≤ 1 := by
    exact_mod_cast p.2.2.trans (by norm_num : (7/10:ℚ) ≤ 1)
  have l : (low a.panel:ℝ) ≤ roof a.panel := by exact_mod_cast p.2.1
  exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left ht hi),
    sub_le_self _ (mul_nonneg (nn.trans l) ht),
    sub_nonneg.mpr (mul_le_of_le_one_left ht (l.trans hi)),
    sub_le_self _ (mul_nonneg nn ht)⟩
end Measured

namespace State
variable (h : State a b f s)
include h
theorem entries :
    eval s (rise a) = a.low b ∧ eval s (limit a) = a.high b ∧
    eval s (bottom a) = (low a.panel:ℝ)*b.t ∧ eval s (ceiling a) = (roof a.panel:ℝ)*b.t := by
  simp only [rise,limit,bottom,ceiling,ev_scale,h.toRead.er,h.toRead.et,Job.low,Job.high]
  simp

theorem bound (m : Measured a b) : (bounds a).Live s := by
  rw [bounds,join_live,facts_live,put_live,both_live]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,
    ev_sub,h.qE,h.entries.2.2.1,h.entries.2.2.2]
  exact ⟨⟨sub_nonneg.mpr m.lowBound,sub_nonneg.mpr m.highBound,fun _ => True.intro⟩,
    fun z => m.clean (by simpa using z)⟩

theorem first_live : ((first a).claims t r q).Live s := by
  have w : (first a).Stamped s (eval s t) (eval s r) (eval s q) := by
    rw [h.toRead.et,h.toRead.er,h.qE];exact h.root
  exact w.live
theorem first_price : eval s ((first a).fare a.key) = a.rootPrice b := h.root.quote _

theorem degree : eval s (discount a) = a.imp b := by
  rw [discount,Job.imp]
  split
  · exact h.toRead.ePress
  · rfl

theorem leftFee : eval s (take a) = -(23/4000)*b.r + a.imp b := by
  rw [take,ev_add,ev_scale,h.toRead.er,h.degree];norm_num

end State
end Signal
end DD.Tile
