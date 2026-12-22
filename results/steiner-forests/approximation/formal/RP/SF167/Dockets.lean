import RP.SF167.Direct
import RP.SF167.VertexFund
namespace R67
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

def tree (g : Net V E D) (P F : Finset E) (J : Finset V) :=
  F.filter fun e => g.owner P F e=J

omit [Fintype D] in
theorem tree_sub : tree g P F J ⊆ F := filter_subset ..

omit [Fintype D] in
theorem exact_trees (g : Net V E D) (P F : Finset E) :
    ∑ J,g.bill (tree g P F J)=g.bill F :=
  sum_fiberwise_of_maps_to (s:=F) (g:=g.owner P F) (t:=univ) (fun _ _ => mem_univ _) _

def sumOver (g : Net V E D) (T : Finset (Era V E)) (z : Era V E → Finset V → ℚ) :=
  ∑ r ∈ T, ∑ U ∈ g.active r.old, z r U*r.len
omit [Fintype D] in
theorem nonnegative_sum {f : Era V E → Finset V → ℚ}
    (hn : ∀ r ∈ T,∀ U ∈ g.active r.old,0 ≤ f r U) :
    0 ≤ sumOver g T f := sum_nonneg fun r hr => sum_nonneg fun U hu =>
  mul_nonneg (hn r hr U hu) r.pos.le

omit [Fintype D] in
theorem sums {f₁ f₂ : Era V E → Finset V → ℚ}
    (hn : ∀ r ∈ T,∀ U ∈ g.active r.old,f₁ r U ≤ f₂ r U) :
    sumOver g T f₁ ≤ sumOver g T f₂ := sum_le_sum fun r hr => sum_le_sum fun U hu =>
  mul_le_mul_of_nonneg_right (hn r hr U hu) r.pos.le

omit [Fintype D] in
theorem sumOver_eq (P F : Finset E) (g : Net V E D) (h : History E)
    {Y : ℚ} (hc : ActualClock g P F h Y T) (f : (V → Bit) → ℚ) :
    sumOver g T (fun _ U => f (Net.tag U)) =
      ∑ i,f ((g.records h P 0).get i).cut * ((g.records h P 0).get i).len := by
  let z (s : Stamp V) := f s.cut*s.len
  exact (hc.account z).symm.trans (Net.sum_get _ z).symm


variable (hc : ActualClock g P F h Y T)
include hc
theorem count_word (f : Mask D → ℚ) :
    (∑ r ∈ T, (∑ U ∈ g.active r.old,f (word g U))*r.len) =
      ∑ i ∈ g.labels P h, f i*g.publicTime P h i := by
  have h1 (r : Era V E) (hr : r ∈ T) :
      (∑ U ∈ g.active r.old, f (word g U)) = ∑ i ∈ g.labels P h, f i*events g r i := by
    rw [←sum_fiberwise_of_maps_to (g:=word g) (t:=g.labels P h)
      (fun _ hu => appears_public hc hr hu)]
    apply sum_congr rfl
    intro i _
    have he (U) (hu : U ∈ showing g r i) : f (word g U) = f i := congrArg f (mem_filter.mp hu).2
    change (∑ U ∈ showing g r i,f (word g U)) = _
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp only [use_time hc,mul_sum]
  rw [sum_comm (s:=g.labels P h)]
  apply sum_congr rfl
  intro r hr
  rw [h1 r hr,sum_mul]
  simp only [mul_assoc]

theorem label_bill (f : Mask D → ℚ) :
    sumOver g T (fun _ U => f (word g U)) =
      ∑ i ∈ g.labels P h, f i*g.publicTime P h i := by
  simpa only [sumOver,sum_mul] using count_word hc f


omit [Fintype D] in
theorem frozen (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    g.closed P (Net.tag U) :=
  fun _ he => g.active_closed hu _ ((hc.origin _ hr).2.1 he)

omit [Fintype D] in
theorem residual_price (hh : g.Progress P g.cost h) (B : Finset E) :
    sumOver g T (fun _ U => g.width B (Net.tag U)) ≤ g.bill B := by
  rw [sumOver_eq P F g h hc (fun l => g.width B l)]
  rw [Net.charge_sum]
  exact sum_le_sum fun _ _ => (g.ledger_funded hh).price _

omit hc in
/-- One physical valuation per true owner. The same entries remain available
as the set chosen by the comparison grows. -/
structure Docket (g : Net V E D) (P F : Finset E) (h : History E)
    (Y : ℚ) (T : Finset (Era V E)) where
  clock : ActualClock g P F h Y T
  history : g.Progress P g.cost h
  minimal : g.Minimal P F
  paths : E → Mask D
  routing : g.Routing P F paths
  roots : Finset V → Finset D
  fixed : ∀ J,∀ d ∈ roots J,g.target P F d=J
  entries : Finset V → Finset (Mask D)
  packet : Mask D → Pouch D
  mark : ∀ J,∀ i ∈ entries J,∀ k,i (packet i k) ≠ 0
  owner : ∀ J,∀ i ∈ entries J,∀ d,i d ≠ 0 → g.target P F d=J
  publicRow : ∀ J,entries J ⊆ g.labels P h
  limitTime : ∀ J,∀ i ∈ entries J,g.lastVisit P h i ≤ Sweep.inv*g.publicTime P h i
  localFee : ∀ J,∀ i ∈ entries J,∀ l z : Net.Arm,
    (Parcel.prepaid g P).within (g.endsAt packet (i,l)) (g.endsAt packet (i,z))
      (Sweep.reach*g.publicTime P h i)
  single : Bool
  priority : single = true → ∀ J, ∀ i ∈ entries J, Pricing.priority g P h i = true
  slope : Finset V → Finset V → ℚ
  limit : ∀ J U, 0 ≤ slope J U ∧
    slope J U ≤ if g.width F (Net.tag U) = 2 ∧ (single = true ∨
        0 < g.width (support F paths (roots J)) (Net.tag U)) then 2*p else p
  budget : ∀ J, ∀ i ∈ g.labels P h,
    sumOver g T (fun _ U => if word g U = i then slope J U else 0) ≤ g.publicTime P h i

end Era
end
end R67
