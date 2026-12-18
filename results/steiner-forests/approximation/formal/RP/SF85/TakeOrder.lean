import RP.SF85.RootJoint
namespace R85.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}


def face (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (i : Mask D) :=
  s i*g.publicTime P h i
def prizes (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (τ : ℚ) (i : Mask D) :=
  max 0 (face g P h s i-τ)
def billed (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (τ : ℚ)
    (x : Bid E D) :=
  x.claim.filter fun i => τ<face g P h s i

def acceptedSale (g : Net V E D) (P : Finset E) (h : History E) (s : Prices D) (τ : ℚ) (x : Bid E D) :
    Sale E D :=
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
    (hi : Rates.pricesOK (g.counter P h hp) s) :
    let τ := (g.counter P h hp).tol
    0 ≤ τ ∧ (∀ i,0 ≤ prizes g P h s τ i) ∧
      ∀ i ∈ g.labels P h,prizes g P h s τ i ≤ g.publicTime P h i := by
  let b := g.counter P h hp
  intro τ
  have ht : 0 ≤ τ := (div_pos (mul_pos Rates.eps_pos b.volume) b.size_pos).le
  exact ⟨ht,fun _ => le_max_left ..,fun i hi' =>
    max_le (g.public_nn ..) ((sub_le_self _ ht).trans
      (mul_le_of_le_one_left (g.public_nn ..) ((hi i hi').2.trans Rates.Jone)))⟩

theorem collect (hp : (g.labels P h).Nonempty) (hs : Sells g P h
    (prizes g P h s (g.counter P h hp).tol) x) :
    let y := acceptedSale g P h s (g.counter P h hp).tol x
    (g.counter P h hp).Used s y ∧ g.TrueOrder P h y := by
  let d := g.counter P h hp
  let τ := d.tol
  let B := billed g P h s τ x
  have ht : 0 ≤ τ := (div_pos (mul_pos Rates.eps_pos d.volume) d.size_pos).le
  have hsub : B ⊆ x.claim := filter_subset _ _
  obtain ⟨h₁,h₂,h₃⟩ := hs
  rw [sum_prizes] at h₃
  change p*g.bill x.buy < (∑ i ∈ B,face g P h s i)-B.card*τ at h₃
  have hn : B.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at h₃
    simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul,sub_zero] at h₃
    exact h₃.not_ge (mul_nonneg p_pos.le (g.bill_nn _))
  have h₄ : 1 ≤ (B.card:ℚ) := by exact_mod_cast card_pos.mpr hn
  have ha := h₂.weaken hsub
  have h5 : p*g.bill x.buy+τ ≤ ∑ i ∈ B,face g P h s i := by
    linarith only [h₃,mul_le_mul_of_nonneg_right h₄ ht]
  exact ⟨⟨hsub.trans h₁,hn,g.bill_nn _,fun i hi => (mem_filter.mp hi).2,h5⟩,
    ⟨rfl,rfl,hsub.trans h₁,hn,ha.basic (fun _ => Badge.wanted_main _)⟩,ha⟩

end
end R85.Parcel
