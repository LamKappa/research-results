import RP.SF85.OwnerOffer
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


omit [Fintype D] in
theorem total_add (g : Net V E D) (T : Finset (Era V E))
    (f f' : Era V E → Finset V → ℚ) :
    sumOver g T (fun r U => f r U+f' r U) = sumOver g T f+sumOver g T f' := by
  simp only [sumOver,add_mul,sum_add_distrib]
omit [Fintype D] in
theorem total_sub (g : Net V E D) (T : Finset (Era V E))
    (f f' : Era V E → Finset V → ℚ) :
    sumOver g T (fun r U => f r U-f' r U) = sumOver g T f-sumOver g T f' := by
  simp only [sumOver,sub_mul,sum_sub_distrib]
omit [Fintype D] in
theorem total_mul (g : Net V E D) (T : Finset (Era V E)) (k : ℚ)
    (f : Era V E → Finset V → ℚ) :
    sumOver g T (fun r U => k*f r U) = k*sumOver g T f := by
  simp only [sumOver,mul_assoc,←mul_sum]
omit [Fintype D] in
theorem total_all {ι : Type} (g : Net V E D) (T : Finset (Era V E)) (A : Finset ι)
    (f : ι → Era V E → Finset V → ℚ) :
    sumOver g T (fun r U => ∑ x ∈ A,f x r U) = ∑ x ∈ A,sumOver g T (f x) := by
  simp only [sumOver,sum_mul]
  rw [sum_comm (s:=A)]
  exact sum_congr rfl fun _ _ => sum_comm
omit [Fintype D] in
theorem sameOver {f f' : Era V E → Finset V → ℚ}
    (he : ∀ r ∈ T,∀ U ∈ g.active r.old,f r U=f' r U) :
    sumOver g T f=sumOver g T f' :=
  sum_congr rfl fun r hr => sum_congr rfl fun _ hu => congrArg (·*r.len) (he _ hr _ hu)

namespace Docket
open Parcel
variable [DecidableEq D] {w' s' : Mask D → ℚ} {τ : ℚ} {a : Docket g P F h Y T}

def under (a : Docket g P F h Y T) (w : Mask D → ℚ) (J : Finset V)
    (f : Finset V → Era V E → Finset V → ℚ) :=
  ∀ I ⊆ a.entries J,∀ r ∈ T,∀ U ∈ g.active r.old,f J r U ≤ a.holds w J I r U

omit [DecidableEq D] in
theorem prize_err (g : Net V E D) (P : Finset E) (h : History E)
    (s : Prices D) (τ : ℚ) (I : Finset (Mask D)) :
    ∑ i ∈ I,s i*g.publicTime P h i ≤ (∑ i ∈ I,prizes g P h s τ i)+I.card*τ := by
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sub_le_iff_le_add.mp (le_max_right ..)

theorem owner_upper {f : Finset V → Era V E → Finset V → ℚ}
    (hw : a.Covers w' s') (ht : 0 ≤ τ) (hI : I ⊆ a.entries J) (hb : a.under w' J f) :
    sumOver g T (f J) + a.bill J (prizes g P h s' τ) I ≤
      (p+2*ε)*g.bill (tree g P F J)+(a.entries J).card*τ := by
  have hl := sums (hb _ hI)
  have hc := charge_users hw hI
  have hu := a.left_over J I
  have hp := prize_err g P h s' τ I
  have hnew := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card hI) : (I.card:ℚ) ≤ (a.entries J).card) ht
  unfold holds at hl
  rw [total_add,total_add] at hl
  unfold bill
  linarith only [hl,hc,hu,hp,hnew]
end Docket
end Era
end
end R85
