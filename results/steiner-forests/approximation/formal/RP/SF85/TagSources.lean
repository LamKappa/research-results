import RP.SF85.Inner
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

def receipt (c : Finset (Mask D)) (J : Finset V) (e : E) :=
  sumOver g T (fun r U => a.piece c J r U e)
def source (c : Finset (Mask D)) (J : Finset V) (i : Mask D) :=
  sumOver g T (fun r U => if word g U=i then a.claimCost c J r U else 0)
def worth (c : Finset (Mask D)) (J : Finset V) (I : Finset (Mask D)) :=
  sumOver g T (fun r U => if word g U ∈ I then a.claimCost c J r U else 0)

theorem basic_width (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (c : Finset (Mask D)) (J : Finset V) (e : E) :
    0 ≤ a.piece c J r U e ∧ a.piece c J r U e ≤ p*g.cap (Net.tag U) e := by
  have h₀ := mul_nonneg p_pos.le (g.cap_nn (Net.tag U) e)
  rw [piece]
  split
  next he =>
    have h₁ := (mem_filter.mp (a.label_sub J U he)).2
    rw [Net.cap,ite_eq_right h₁,mul_one]
    refine ⟨div_nonneg (a.claim_bound hr hu c J).1 (Nat.cast_nonneg _),?_⟩
    rcases a.pertains_or c J r U with h|h
    · have ha : 0 < (↑(a.labelEdges J U).card:ℚ) := by exact_mod_cast (a.enough_units hr hu h).1
      exact (div_le_iff₀ ha).mpr ((a.enough_units hr hu h).2.trans_eq (mul_comm ..))
    rw [h,zero_div];exact p_pos.le
  next => exact ⟨le_rfl,h₀⟩

theorem affordable (c : Finset (Mask D)) (J : Finset V) (e : E) :
    0 ≤ a.receipt c J e ∧ a.receipt c J e ≤ p*g.cost e := by
  refine ⟨nonnegative_sum (fun r hr U hu => (a.basic_width hr hu c J e).1),?_⟩
  let f l := p*g.cap l e
  have hs := sumOver_eq P F g h a.clock f
  have ht : a.receipt c J e ≤ sumOver g T (fun _ U => f (Net.tag U)) :=
    sums fun _ hr _ hu => (a.basic_width hr hu c J e).2
  apply ht.trans
  rw [hs]
  simp only [f,mul_assoc,←mul_sum]
  exact mul_le_mul_of_nonneg_left ((g.ledger_funded a.history).price _) p_pos.le

theorem rebate_total (c : Finset (Mask D)) (J : Finset V) (I' : Finset E) :
    (∑ e ∈ tree g P F J \ I',a.receipt c J e) ≤ p*g.bill (tree g P F J \ I') := by
  rw [Net.bill,mul_sum]
  exact sum_le_sum fun e _ => (a.affordable c J e).2

theorem sources (c : Finset (Mask D)) (J : Finset V) (I : Finset (Mask D)) :
    (∑ i ∈ I,a.source c J i) = a.worth c J I := by
  unfold source worth sumOver
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [←sum_mul,sum_ite_eq]

theorem source_bounds (c : Finset (Mask D)) (J : Finset V) (hi : i ∈ g.labels P h) :
    0 ≤ a.source c J i ∧
    a.source c J i ≤ a.rate i*g.publicTime P h i := by
  constructor
  · apply nonnegative_sum
    intro r hr U hu
    split
    · exact (a.claim_bound hr hu c J).1
    · exact le_rfl
  let f j := if j=i then a.rate j else 0
  have he : sumOver g T (fun _ U => f (word g U)) = a.rate i*g.publicTime P h i := by
    rw [label_bill a.clock f]
    simp [f,ite_mul,hi]
  rw [←he]
  apply sums
  intro r hr U hu
  simp only [f]
  split
  · exact (a.claim_bound hr hu c J).2
  · exact le_rfl
end Docket
end Era
end
end R85
