import RP.Relay.ReplyGrid
namespace Relay
open Finset

/-- Public closure times and a single fixed representative per word.
No comparison tree occurs in this data. -/
structure Users (I D : Type) where
  order : Desk I
  contains : I → D → Bool
  point : I → D
  endTime : I → ℚ
  closes : D → ℚ

variable {I D : Type} [DecidableEq I]

namespace Users
variable (u : Users I D)
def words (d : D) := u.order.keys.filter (fun i => u.contains i d)

structure Sound : Prop where
  entry : ∀ i ∈ u.order.keys, u.contains i (u.point i) = true
  clock : ∀ d, ∑ i ∈ u.words d, u.order.y i = 2*u.closes d
  last : ∀ i ∈ u.order.keys, ∀ d, u.contains i d = true → u.closes d ≤ u.endTime i

def width (i : I) := u.order.y i/u.endTime i

def peers (i : I) := (u.words (u.point i)).erase i

def toll (s : I → ℚ) (i : I) :=
  (∑ j ∈ u.peers i, exposure (u.order.ideal s j)*u.order.y j)/u.order.y i

variable {u} (hu : u.Sound) {i : I}
include hu

omit [DecidableEq I] in
theorem entered (hi : i ∈ u.order.keys) : i ∈ u.words (u.point i) :=
  mem_filter.mpr ⟨hi,hu.entry _ hi⟩

omit [DecidableEq I] in
theorem whole {d : D} (hi : i ∈ u.words d) : u.order.y i ≤ 2*u.closes d := by
  rw [←hu.clock]
  exact single_le_sum (fun j hj => (u.order.positive j (mem_filter.mp hj).1).le) hi

omit [DecidableEq I] in
theorem last_true (hi : i ∈ u.order.keys) : u.order.y i ≤ 2*u.endTime i :=
  (whole hu (entered hu hi)).trans
    (mul_le_mul_of_nonneg_left (hu.last _ hi _ (hu.entry i hi)) (by norm_num))

omit [DecidableEq I] in
theorem end_pos (hi : i ∈ u.order.keys) : 0 < u.endTime i := by
  linarith only [last_true hu hi,u.order.positive i hi]

omit [DecidableEq I] in
theorem width_spec (hi : i ∈ u.order.keys) : 0 < u.width i ∧ u.width i ≤ 2 :=
  ⟨div_pos (u.order.positive i hi) (end_pos hu hi),
   (div_le_iff₀ (end_pos hu hi)).mpr (last_true hu hi)⟩

omit [DecidableEq I] in
theorem flux {d : D} (hne : (u.words d).Nonempty) :
    (∑ i ∈ u.words d, u.width i/2) ≤ 1 := by
  obtain ⟨i,hi⟩ := hne
  have h0 : 0 < u.closes d := by
    linarith only [u.order.positive i (mem_filter.mp hi).1,whole hu hi]
  have ht : (∑ j ∈ u.words d, u.width j/2) ≤
      ∑ j ∈ u.words d, (u.order.y j/u.closes d)/2 := by
    apply sum_le_sum
    intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (u.order.positive j ha).le h0 (hu.last j ha d hb))
      (by norm_num)
  apply ht.trans
  simp only [div_eq_mul_inv,←sum_mul,hu.clock]
  field_simp
  exact le_rfl

theorem toll_bounds (s : I → ℚ) (hi : i ∈ u.order.keys) :
    0 ≤ u.toll s i ∧ u.toll s i ≤ p*expiry (u.width i) := by
  have hy := u.order.positive i hi
  have he := end_pos hu hi
  have hk : ∀ j ∈ u.peers i, j ∈ u.order.keys :=
    fun _ hj => (mem_filter.mp (mem_of_mem_erase hj)).1
  unfold toll
  refine ⟨div_nonneg (sum_nonneg fun j hj => mul_nonneg (exposure_bound _).1
    (u.order.positive j (hk _ hj)).le) hy.le,?_⟩
  rw [div_le_iff₀ hy]
  apply (sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (exposure_bound (u.order.ideal s j)).2
      (u.order.positive j (hk _ hj)).le).trans
  rw [←mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ppos.le
  have ht : expiry (u.width i)*u.order.y i = 2*u.endTime i-u.order.y i := by
    unfold width expiry
    field_simp
  rw [ht]
  have hs := sum_erase_add (u.words (u.point i)) u.order.y (entered hu hi)
  rw [hu.clock] at hs
  unfold peers
  linarith only [hs,hu.last _ hi _ (hu.entry _ hi)]

end Users
end Relay

