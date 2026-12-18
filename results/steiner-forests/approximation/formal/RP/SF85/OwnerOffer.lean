import RP.SF85.Blocked
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

def collides (i j : Mask D) := ∃ k : Width,j (a.packet i k) ≠ 0
def tariff (w : Mask D → ℚ) (i j : Mask D) :=
  if j=i then a.rate i else if a.collides i j then w j else 0
def paid (w : Mask D → ℚ) (I : Finset (Mask D)) (i : Mask D) := ∑ j ∈ I,a.tariff w j i
def missing (J : Finset V) (I : Finset (Mask D)) (U : Finset V) :=
  p*(g.width (tree g P F J \ a.goods J I) (Net.tag U) : ℚ)
def holds (w : Mask D → ℚ) (J : Finset V) (I : Finset (Mask D)) (r : Era V E) (U : Finset V) :=
  a.missing J I U + a.claimCost I J r U + a.paid w I (word g U)

structure Covers (a : Docket g P F h Y T) (w s : Mask D → ℚ) : Prop where
  nonnegative : ∀ i ∈ g.labels P h,0 ≤ w i
  enough : ∀ J,∀ i ∈ a.entries J,(∑ j ∈ g.labels P h,a.tariff w i j*g.publicTime P h j) ≤
    s i*g.publicTime P h i

variable {w' s' : Mask D → ℚ} {r₀ : ℚ} {a}

omit [DecidableEq D] in
theorem paid_nn (hw : a.Covers w' s') (hi : i ∈ g.labels P h) (I : Finset (Mask D)) :
    0 ≤ a.paid w' I i := by
  apply sum_nonneg
  intro j _
  unfold tariff
  split
  next he => exact (a.limit j (he ▸ hi)).1
  split
  · exact hw.nonnegative _ hi
  exact le_rfl

omit [DecidableEq D] in
theorem paid_one (hw : a.Covers w' s') (hi : i ∈ g.labels P h) (hj : j ∈ I) :
    a.tariff w' j i ≤ a.paid w' I i := by
  apply single_le_sum _ hj
  intro k _
  unfold tariff
  split
  next he => exact (a.limit k (he ▸ hi)).1
  split
  · exact hw.nonnegative _ hi
  exact le_rfl

theorem missing_nn (a : Docket g P F h Y T) (J : Finset V) (I : Finset (Mask D)) (U : Finset V) :
    0 ≤ a.missing J I U := mul_nonneg p_pos.le (Nat.cast_nonneg _)

theorem holds_nn (hw : a.Covers w' s') (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (J : Finset V) (I : Finset (Mask D)) : 0 ≤ a.holds w' J I r U :=
  add_nonneg (add_nonneg (a.missing_nn ..) (a.claim_bound hr hu _ _).1)
    (paid_nn hw (appears_public a.clock hr hu) _)

theorem own (hw : a.Covers w' s') (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hi : word g U ∈ I) (J : Finset V) : a.rate (word g U) ≤ a.holds w' J I r U := by
  have ht := paid_one hw (appears_public a.clock hr hu) hi
  rw [tariff,ite_eq_left rfl] at ht
  exact ht.trans (le_add_of_nonneg_left
    (add_nonneg (a.missing_nn ..) (a.claim_bound hr hu _ _).1))

omit [DecidableEq D] in
theorem charge_users (hw : a.Covers w' s') (hI : I ⊆ a.entries J) :
    sumOver g T (fun _ U => a.paid w' I (word g U)) ≤ ∑ i ∈ I, s' i*g.publicTime P h i := by
  rw [label_bill a.clock (a.paid w' I)]
  unfold paid
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_le_sum fun j hj => hw.enough J j (hI hj)

theorem left_over (a : Docket g P F h Y T) (J : Finset V) (I : Finset (Mask D)) :
    sumOver g T (fun _ U => a.missing J I U)+p*g.bill (a.goods J I) ≤ p*g.bill (tree g P F J) := by
  have ht := residual_price a.clock a.history (tree g P F J \ a.goods J I)
  have hh : g.bill (tree g P F J \ a.goods J I)+g.bill (a.goods J I) = g.bill (tree g P F J) :=
    sum_sdiff fun _ hi => a.includes hi
  simp only [missing,sumOver,mul_assoc,←mul_sum] at ht ⊢
  rw [←mul_add,←hh]
  exact mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) p_pos.le
end Docket
end Era
end
end R85
