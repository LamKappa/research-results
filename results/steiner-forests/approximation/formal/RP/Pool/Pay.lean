import RP.Pool.Posted
namespace Rates
open Finset
namespace Pool
variable {I : Type} [DecidableEq I] {A B S : Finset I} {i j : I}
    {b : Pool I}


variable (c : Pool I)
def references (A : Finset I) (j : I) := A.filter fun i => j ∈ c.touched i
def owes (A : Finset I) (j : I) := j ∈ A.biUnion c.touched
instance owes_dec (A : Finset I) (j : I) : Decidable (c.owes A j) := by
  unfold owes;infer_instance
def saved (A : Finset I) := ∑ j ∈ c.keys,
   ((c.references A j).card - 1:ℕ) * (c.external j * c.y j)

theorem references_iff : (c.references A j).Nonempty ↔ c.owes A j := by
  simp only [references,owes,Finset.Nonempty,mem_filter,mem_biUnion]

theorem references_mul (A : Finset I) (j : I) :
    ((c.references A j).card:ℚ) * (c.external j * c.y j) =
    ∑ i ∈ A,if j ∈ c.touched i then c.external j*c.y j else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem charge_total (A : Finset I) :
    ∑ i ∈ A,c.charge c.active i =
    ∑ j ∈ c.keys, ((c.references A j).card:ℚ) * (c.external j * c.y j) := by
  simp_rw [references_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have he : c.keys.filter (fun j => j ∈ c.touched i)=c.touched i := by
    ext j
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [he]
  rfl

theorem duplicates (A : Finset I) :
    ∑ i ∈ A,c.charge c.active i =
    (∑ j ∈ A.biUnion c.touched,c.external j*c.y j)+c.saved A := by
  have hsub : A.biUnion c.touched ⊆ c.keys := by
    intro j hj
    obtain ⟨_,_,hj⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hj).1
  have hh : c.keys.filter (c.owes A)=A.biUnion c.touched := by
    ext j
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  rw [charge_total,←hh,sum_filter,saved,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split
  next h =>
    have ht := card_pos.mpr ((c.references_iff).mpr h)
    have hx : 1 ≤ (c.references A j).card := ht
    rw [Nat.cast_sub hx,Nat.cast_one]
    ring
  next h =>
    have ht := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
      (fun hh => h ((c.references_iff).mp hh)))
    rw [ht];norm_num

variable (hb : b.Sound)
include hb
theorem Sound.cost_identity (hi : i ∈ b.active) :
    b.reserve i*b.y i+b.charge b.active i=b.s i*b.y i := by
  have hy := hb.positive _ (hb.sub (b.active_sub hi))
  rw [(b.open_eq hi).2.2,(b.open_eq hi).2.1,load,sub_mul,div_mul_cancel₀ _ hy.ne',sub_add_cancel]

theorem Sound.balanced (ha : A ⊆ b.active) :
    (∑ i ∈ A,b.reserve i*b.y i)+(∑ j ∈ A.biUnion b.touched,b.external j*b.y j)+b.saved A
      = ∑ i ∈ A,b.s i*b.y i := by
  rw [add_assoc,←b.duplicates,←sum_add_distrib]
  exact sum_congr rfl fun i hi => hb.cost_identity (ha hi)

theorem Sound.paid (ha : A ⊆ b.active) :
    (∑ i ∈ A,b.reserve i*b.y i)+(∑ j ∈ A.biUnion b.touched,b.external j*b.y j)
      ≤ ∑ i ∈ A,b.s i*b.y i := by
  rw [← hb.balanced ha]
  exact le_add_of_nonneg_right (sum_nonneg fun j hj =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (b.ext_bounds j).1 (hb.positive j hj).le))

theorem Sound.incoming (hi : i ∈ b.keys) : b.chargeRate i*b.y i ≤ b.charge b.active i :=
  (le_div_iff₀ (hb.positive i hi)).mp (hb.budget_limit hi).2.2
end Pool
end Rates
