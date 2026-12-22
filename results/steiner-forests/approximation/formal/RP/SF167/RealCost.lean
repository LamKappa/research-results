import RP.SF167.GuardTrim
import RP.SF167.Estimates
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

variable [Fintype E]
def metric (x y : V) : ℚ :=
  if g.walk univ x y then Parcel.direct g x y/R67.p else 0

theorem metric_route (hw : g.walk univ x y) : g.within x y (g.metric x y) := by
  rw [metric,ite_eq_left hw]
  obtain ⟨F,hf,hc⟩ := Parcel.direct_link hw
  exact ⟨F,hf,(le_div_iff₀' p_pos).mpr hc⟩

theorem metric_nn (x y : V) : 0 ≤ g.metric x y := by
  by_cases hw : g.walk univ x y
  · exact (g.metric_route hw).nn
  rw [metric,ite_eq_right hw]

omit [Fintype V] [DecidableEq V] in
theorem within.raw {g : Net V E D} (hw : g.within x y c) : g.walk univ x y := by
  obtain ⟨F,hf,_⟩ := hw
  exact g.lift_walk hf (subset_univ _)

theorem metric_le (hw : g.within x y c) : g.metric x y ≤ c := by
  rw [metric,ite_eq_left hw.raw]
  exact (div_le_iff₀' p_pos).mpr (Parcel.direct_le hw.link)

@[simp] theorem metric_self (x : V) : g.metric x x=0 :=
  le_antisymm (g.metric_le (g.within_self _)) (g.metric_nn ..)

def amount (e : V × V) := g.metric e.1 e.2
def fare (W : Finset (V × V)) := ∑ e ∈ W,g.amount e

theorem raw_fare (W : Finset (V × V)) : 0 ≤ g.fare W := sum_nonneg fun _ _ => g.metric_nn ..

theorem cost_pairs {ι : Type} {B : Finset ι} {f : ι → V × V} {z : ι → ℚ}
    (h : ∀ i ∈ B,g.within (f i).1 (f i).2 (z i)) :
    g.fare (B.image f) ≤ ∑ i ∈ B,z i :=
  (billed_image (q:=g.amount) (fun _ => g.metric_nn ..) f B).trans
    (sum_le_sum fun _ hi => g.metric_le (h _ hi))

theorem fare_union (W N : Finset (V × V)) :
    g.fare (W ∪ N) ≤ g.fare W + g.fare N := by
  have h : g.fare (W ∪ N) + g.fare (W ∩ N) = g.fare W + g.fare N := sum_union_inter
  exact (le_add_of_nonneg_right (g.raw_fare _)).trans h.le

theorem fare_mono (hs : W₁ ⊆ W₂) : g.fare W₁ ≤ g.fare W₂ :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => g.metric_nn ..

theorem fare_family {ι : Type} (A : Finset ι) (f : ι → Finset (V × V)) :
    g.fare (A.biUnion f) ≤ ∑ i ∈ A,g.fare (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [fare]
  | @insert i s h ih =>
    rw [biUnion_insert,sum_insert h]
    exact (g.fare_union _ _).trans (add_le_add le_rfl ih)

end
end R67.Net
