import RP.SF85.GroupPay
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

def values (w : Mask D → ℚ) (J : Finset V) (r : Era V E) (U : Finset V) :=
  (a.entries J).powerset.image fun I => a.holds w J I r U
theorem value_has (w : Mask D → ℚ) (J : Finset V) (r : Era V E) (U : Finset V) :
    (a.values w J r U).Nonempty := by
  exact ⟨_,mem_image_of_mem _ (mem_powerset.mpr (empty_subset _))⟩

/-- A lower bound in the comparison proof only. The executable plate
does not construct this set or compute any of its minima. -/
def minimum (w : Mask D → ℚ) (J : Finset V) (r : Era V E) (U : Finset V) :=
  (a.values w J r U).min' (a.value_has w J r U)
def receipts (w : Mask D → ℚ) (r : Era V E) (U : Finset V) :=
  ∑ J,a.minimum w J r U

theorem under_all (w : Mask D → ℚ) (J : Finset V) :
    a.under w J (a.minimum w) :=
  fun _ hI r _ U _ => min'_le _ _
    (mem_image_of_mem (fun I => a.holds w J I r U) (mem_powerset.mpr hI))

theorem lower (w : Mask D → ℚ) {c : ℚ}
    (h : ∀ I ⊆ a.entries J,c ≤ a.holds w J I r U) :
    c ≤ a.minimum w J r U := by
  obtain ⟨I,hi,he⟩ := mem_image.mp (min'_mem _ (a.value_has w J r U))
  exact (h I (mem_powerset.mp hi)).trans_eq he

variable {a} {s' w' : Mask D → ℚ}
theorem Covers.nn (hw : a.Covers w' s') (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (J : Finset V) : 0 ≤ a.minimum w' J r U :=
  a.lower w' fun _ _ => holds_nn hw hr hu J _

theorem Covers.enough_here (hw : a.Covers w' s') (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (J : Finset V) : a.minimum w' J r U ≤ a.receipts w' r U :=
  single_le_sum (s:=univ) (fun K _ => hw.nn hr hu K) (mem_univ J)
theorem Covers.sum_nn (hw : a.Covers w' s') (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    0 ≤ a.receipts w' r U := sum_nonneg fun _ _ => hw.nn hr hu _

theorem sum_window (h : a.Covers w' s') {c : ℚ}
    (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hmin : ∀ I ⊆ a.entries J,c ≤ a.holds w' J I r U) :
    c ≤ a.receipts w' r U :=
  (a.lower _ hmin).trans (h.enough_here hr hu J)

theorem guarantees (h : a.Covers w' s') {c : ℚ}
    (hr : r ∈ T) (hu : U ∈ g.active r.old) (I : Finset (Mask D))
    (hmin : c ≤ a.missing J I U + a.claimCost I J r U) :
    c ≤ a.holds w' J I r U :=
  hmin.trans (le_add_of_nonneg_right (paid_nn h (appears_public a.clock hr hu) _))

theorem covered_of_use (h : a.Covers w' s') (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hi : i ∈ I) (ne : i ≠ word g U) (hc : a.collides i (word g U)) (J : Finset V) :
    w' (word g U) ≤ a.holds w' J I r U := by
  have ht := paid_one h (appears_public a.clock hr hu) hi
  rw [tariff,ite_eq_right (Ne.symm ne),ite_eq_left hc] at ht
  exact ht.trans (le_add_of_nonneg_left
    (add_nonneg (a.missing_nn ..) (a.claim_bound hr hu _ _).1))
end Docket
end Era
end
end R85
