import RP.SF167.TrueQuote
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


end Era
end
end R67
