import RP.Pool.Stable
namespace Rates
open Finset
namespace Pool
variable {I : Type} [DecidableEq I] {A B S : Finset I} {i j : I}
    {b : Pool I}

variable (c : Pool I)

def state (i : I) :=
  if i ∈ c.active then State.openQ else if i ∈ c.eligible then State.closed else State.absent
def chargeRate (i : I) :=
  if i ∈ c.active then c.load c.active i else if i ∈ c.eligible then c.budget i else 0
def reserve (i : I) := if i ∈ c.active then c.s i-c.chargeRate i else 0
def external (i : I) := c.outside c.active i
def guaranteed (i : I) := if i ∈ c.active then c.reserve i else c.external i
def minimum (i : I) := money (c.s i) (c.x i)
def price (i : I) := win (c.s i) (c.x i) (c.state i)
def answer (i : I) := reply (c.s i) (c.x i) (c.chargeRate i) (c.state i)
def choice (i : I) := plan (c.s i) (c.x i) (c.chargeRate i) (c.state i)
def coord (i : I) := ratio (c.s i) (c.chargeRate i)

theorem excluded : c.state i=.absent ↔ i ∉ c.eligible := by
  unfold state
  by_cases hi : i ∈ c.active
  · simp [hi,c.active_sub hi]
  simp [hi]

theorem live : c.state i=.openQ ↔ i ∈ c.active := by
  unfold state
  split <;> simp_all
  split <;> simp

theorem ext_bounds (i : I) : 0 ≤ c.external i ∧ c.external i ≤ p := by
  refine ⟨c.available_nn ..,?_⟩
  unfold external outside
  split
  · exact ppos.le
  exact min_le_left ..

theorem open_eq (hi : i ∈ c.active) :
    c.external i=0 ∧ c.chargeRate i=c.load c.active i ∧ c.reserve i=c.s i-c.chargeRate i := by
  simp only [external,outside,chargeRate,reserve,ite_eq_left hi,and_self]
variable (hb : b.Sound)
include hb

omit [DecidableEq I] in
theorem Sound.budget_nn (hi : i ∈ b.keys) : 0 ≤ b.budget i :=
  sub_nonneg.mpr (below (hb.prices i hi).1)
theorem Sound.budget_limit (hi : i ∈ b.keys) :
    0 ≤ b.chargeRate i ∧ b.chargeRate i ≤ b.budget i ∧
    b.chargeRate i ≤ b.load b.active i := by
  unfold chargeRate
  split
  next ht => exact ⟨hb.cost hi _,b.stays ht,le_rfl⟩
  next ht =>
    split
    next he => exact ⟨hb.budget_nn hi,le_rfl,(hb.refused he ht).le⟩
    exact ⟨le_rfl,hb.budget_nn hi,hb.cost hi _⟩

theorem Sound.reserve_bound (hi : i ∈ b.keys) :
    0 ≤ b.reserve i ∧ b.reserve i ≤ b.s i := by
  unfold reserve
  split
  · exact ⟨sub_nonneg.mpr ((hb.budget_limit hi).2.1.trans
      (sub_le_self _ (unonneg _))),sub_le_self _ (hb.budget_limit hi).1⟩
  exact ⟨le_rfl,(hb.prices _ hi).1⟩

theorem Sound.matches (hi : i ∈ b.keys) :
    (b.price i).D=b.external i ∧ (b.price i).money=b.minimum i ∧
    (b.price i).e (b.coord i)=b.chargeRate i ∧
    (b.price i).g (b.coord i)=b.reserve i ∧
    (b.price i).credit (b.coord i)=b.guaranteed i := by
  obtain ⟨he,hu,_⟩ := hb.budget_limit hi
  obtain ⟨h1,h2,h3,h4,h5⟩ := public_prices (x:=b.x i) (b.state i) he hu
  unfold price coord
  rw [h1,h2,h3,h4,h5]
  by_cases h : i ∈ b.active
  · simp [state,h,external,outside,minimum,money,reserve,guaranteed]
  by_cases he : i ∈ b.eligible <;>
    simp [state,h,he,external,outside,minimum,money,reserve,guaranteed,chargeRate,budget]

theorem Sound.answer (hi : i ∈ b.keys) :
    (b.price i).applies (b.coord i) (b.answer i) (b.choice i) ∧
    (b.minimum i=0 → (b.answer i).l=0) :=
  valid _ (hb.prices _ hi).1 (hb.prices _ hi).2 (hb.fits _ hi).1 (hb.fits _ hi).2
    (hb.budget_limit hi).1 (hb.budget_limit hi).2.1

theorem Sound.first_only (hi : i ∈ b.keys) (hl : 0 < (b.answer i).l) :
    i ∈ b.eligible ∧ 1 < b.x i ∧ 0 < b.minimum i := by
  obtain ⟨hv,hm⟩ := hb.answer hi
  have hp : i ∈ b.eligible :=
    Classical.byContradiction fun h => hl.ne' (hv.1.2.2.2.2.2.2.2 ((b.excluded).mpr h))
  have hne : b.minimum i ≠ 0 := fun he => hl.ne' (hm he)
  unfold minimum money at hne ⊢
  split at hne
  next h =>
    rw [ite_eq_left h]
    exact ⟨hp,h,lt_of_le_of_ne (le_max_left ..) (Ne.symm hne)⟩
  exact False.elim (hne rfl)
end Pool
end Rates
