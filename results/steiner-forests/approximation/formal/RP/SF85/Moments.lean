import RP.SF85.TrueCross
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype D] [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G T : Finset E} {l : V → Bit} {d e : D} {i j : E}
    {A B : Finset R} {Z : R → Stamp V} {σ : Mask D}

def widthCost (g : Net V E D) (Z : R → Stamp V) (A : Finset R)
    (σ : Mask D) (f : R → ℚ) := ∑ i ∈ fiber A (g.word Z) σ, f i * (Z i).len
def paidCross (g : Net V E D) (F : Finset E) (Z : R → Stamp V) (A : Finset R)
    (σ : Mask D) := g.widthCost Z A σ fun i => g.width F (Z i).cut
def partTime (g : Net V E D) (Z : R → Stamp V) (A : Finset R)
    (σ : Mask D) (f : R → Prop) :=
  g.widthCost Z A σ fun i => if f i then 1 else 0
def twinTime (g : Net V E D) (F : Finset E) (Z : R → Stamp V) (A : Finset R)
    (σ : Mask D) := g.partTime Z A σ fun i => g.width F (Z i).cut = 2
def singleTime (g : Net V E D) (F : Finset E) (Z : R → Stamp V) (A : Finset R)
    (σ : Mask D) := g.exposure Z (g.singles F Z A) σ


omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem partTime_filter (g : Net V E D) (Z : R → Stamp V) (A : Finset R)
    (σ : Mask D) (f : R → Prop) :
    g.partTime Z A σ f = g.exposure Z (A.filter f) σ := by
  have he : (fiber A (g.word Z) σ).filter f = fiber (A.filter f) (g.word Z) σ := by
    ext r; simp [fiber,and_comm,and_assoc]
  simp only [partTime,widthCost,ite_mul,one_mul,zero_mul,← sum_filter,he,exposure]

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem exposure_nn (g : Net V E D) (Z : R → Stamp V) (A : Finset R) (σ : Mask D) :
    0 ≤ g.exposure Z A σ := sum_nonneg fun i _ => (Z i).pos.le

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem single_filter (g : Net V E D) (F : Finset E) (Z : R → Stamp V)
    (A : Finset R) (σ : Mask D) :
    g.singleTime F Z A σ = g.partTime Z A σ (fun i => g.width F (Z i).cut = 1) := by
  rw [partTime_filter,singleTime,singles]
  apply congrArg (fun K => g.exposure Z K σ)
  ext i
  simp [onlyOne_iff]

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem part_range (g : Net V E D) (Z : R → Stamp V) (A : Finset R) (σ : Mask D)
    (f : R → Prop) : 0 ≤ g.partTime Z A σ f ∧ g.partTime Z A σ f ≤ g.exposure Z A σ := by
  rw [partTime_filter]
  exact ⟨g.exposure_nn _ _ _,sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (filter_subset _ _)) fun i _ _ => (Z i).pos.le⟩

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem exposure_bound (g : Net V E D) (F : Finset E) (Z : R → Stamp V) (A : Finset R)
    (σ : Mask D) : g.twinTime F Z A σ ≤ g.exposure Z A σ - g.singleTime F Z A σ := by
  rw [le_sub_iff_add_le,single_filter,twinTime,partTime,partTime,widthCost,widthCost,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have := (Z i).pos
  split_ifs <;> first | omega | linarith

omit [DecidableEq V] [Fintype V] in
theorem true_mass (hf : g.completes P F) (hb : g.Funded P Z A) (σ : Mask D) :
    3*g.exposure Z A σ - 2*g.singleTime F Z A σ - g.twinTime F Z A σ ≤
      g.paidCross F Z A σ := by
  rw [single_filter,twinTime,partTime,partTime,paidCross,exposure,widthCost,widthCost,widthCost,
    mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have h1 := (mem_filter.mp hi).1
  have he := width_pos hf (hb.old _ h1) (hb.active _ h1)
  have ht := (Z i).pos
  by_cases hs : g.width F (Z i).cut = 1
  · simp [hs]; linarith only [ht]
  by_cases hd : g.width F (Z i).cut = 2
  · simp [hd]; linarith only [ht]
  have hh : (3:ℚ) ≤ g.width F (Z i).cut := by exact_mod_cast (show 3 ≤ g.width F (Z i).cut by omega)
  rw [ite_eq_right hs,ite_eq_right hd]
  linarith only [mul_le_mul_of_nonneg_right hh ht.le]

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem pay_sum (g : Net V E D) (F : Finset E) (Z : R → Stamp V) (A : Finset R) :
    ∑ σ, g.paidCross F Z A σ = ∑ i ∈ A, (g.width F (Z i).cut:ℚ) * (Z i).len :=
  sum_fiberwise_of_maps_to (s:=A) (g:=g.word Z) (fun _ _ => mem_univ _) (fun i => (g.width F (Z i).cut:ℚ)*(Z i).len)

omit [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype D] in
theorem charge_sum (g : Net V E D) (F : Finset E) (Z : R → Stamp V) (A : Finset R) :
    ∑ i ∈ A, (g.width F (Z i).cut:ℚ) * (Z i).len =
      ∑ e ∈ F, ∑ i ∈ A, g.charge (Z i) e := by
  simp only [width_sum,sum_mul,charge]
  rw [sum_comm]

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem pay_budget (hb : g.Funded P Z A) (F : Finset E) :
    ∑ σ, g.paidCross F Z A σ ≤ g.bill F := by
  rw [pay_sum,charge_sum]
  exact sum_le_sum fun e _ => hb.price e

end
end R85.Net

