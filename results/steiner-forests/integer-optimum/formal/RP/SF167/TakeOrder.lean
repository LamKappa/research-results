import RP.SF167.RootJoint
import RP.SF167.Display
namespace R67.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}


def face (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (i : Mask D) :=
  p*s i*g.publicTime P h i
def prizes (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (τ : ℚ) (i : Mask D) :=
  max 0 (face g P h s i-τ)
def billed (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (τ : ℚ)
    (x : Bid E D) :=
  x.claim.filter fun i => τ<face g P h s i

def acceptedSale (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (τ : ℚ) (x : Bid E D) :
    Pricing.Order E D :=
  let B := billed g P h s τ x
  ⟨x.narrow B,B,g.bill x.buy⟩

variable {s : Prices D} {hp : (g.labels P h).Nonempty} {x : Bid E D} {τ : ℚ}

omit [DecidableEq D] in
theorem sum_prizes (g : Net V E D) (P : Finset E) (h : History E)
    (s : Prices D) (τ : ℚ) (x : Bid E D) :
    (∑ i ∈ x.claim,prizes g P h s τ i) =
    (∑ i ∈ billed g P h s τ x,face g P h s i)-(billed g P h s τ x).card*τ := by
  rw [billed,←nsmul_eq_mul,←sum_const,←sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro i _
  unfold prizes
  split
  next he => exact max_eq_right (sub_nonneg.mpr he.le)
  next he => exact max_eq_left (sub_nonpos.mpr (le_of_not_gt he))


omit [DecidableEq D] in
theorem charge_ok (hp : (g.labels P h).Nonempty) (s : Prices D)
    (hi : Pricing.announced g P h s) :
    let τ := (Pricing.desk g P h hp).tol
    0 ≤ τ ∧ (∀ i,0 ≤ prizes g P h s τ i) ∧
      ∀ i ∈ g.labels P h,prizes g P h s τ i ≤ g.publicTime P h i := by
  intro τ
  have ht : 0 ≤ τ := (Pricing.desk g P h hp).tol_pos.le
  refine ⟨ht,fun _ => le_max_left ..,fun i hi' => max_le (g.public_nn ..) ?_⟩
  have h₀ : s i ≤ quoteCap :=
    (hi i hi').2.trans ((Pricing.desk _ _ _ hp).cap_range i).2
  have h₁ := (mul_le_mul_of_nonneg_left h₀ p_pos.le).trans caps.2.1.le
  exact (sub_le_self _ ht).trans (mul_le_of_le_one_left (g.public_nn ..) h₁)

theorem collect (hp : (g.labels P h).Nonempty)
    (hs : Sells g P h (prizes g P h ((Pricing.desk g P h hp).shown s) (Pricing.desk g P h hp).tol) x) :
    let d := Pricing.desk g P h hp
    let y := acceptedSale g P h (d.shown s) d.tol x
    d.used s y ∧ Pricing.accepted g P h y := by
  let d := Pricing.desk g P h hp
  let B := billed g P h (d.shown s) d.tol x
  have ht : B ⊆ x.claim := filter_subset _ _
  have hh : ∀ i,prizes g P h (d.shown s) d.tol i = d.award s i := fun _ => rfl
  have h₀ : ∑ i ∈ B,d.award s i = ∑ i ∈ x.claim,prizes g P h (d.shown s) d.tol i := by
    simp only [hh]
    apply sum_subset ht
    intro i hi hn
    have hc : ¬ d.tol < face g P h (d.shown s) i := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    exact max_eq_left (sub_nonpos.mpr (le_of_not_gt hc))
  have h₁ : p*g.bill x.buy < ∑ i ∈ B,d.award s i := (hs.2.2).trans_eq h₀.symm
  have hn : B.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at h₁
    exact h₁.not_ge (mul_nonneg p_pos.le (g.bill_nn _))
  have hv := (hs.2.1.weaken ht).basic (fun _ => Badge.wanted_main _)
  refine ⟨⟨ht.trans hs.1,hn,g.bill_nn _,?_,h₁⟩,rfl,rfl,ht.trans hs.1,hn,hv⟩
  intro i hi
  exact lt_of_lt_of_le (sub_pos.mpr (mem_filter.mp hi).2) (le_max_right ..)
end
end R67.Parcel
