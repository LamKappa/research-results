import RP.SF85.PriceReturn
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

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)

def credit (a : Scene g P F h Y T) :=
  g.travel P F h periods a.paths (finalMask g P F T)
theorem rebate_value (i : Mask D) :
    across g P h v.rebateAt i =
      v.part i * across g P h (firstPart g F) i +
      (v.part i - v.tau i) * across g P h (splitFee a) i +
       v.tau i * (across g P h (secondPart g P F) i - offset g P h i*g.publicTime P h i) := by
  let Z := (g.records h P 0).get
  let C := fiber univ (g.word Z) i
  have h0 (j) (hj : j ∈ C) : g.sig (Z j).cut=i := (mem_filter.mp hj).2
  simp only [across,Net.publicTime,Net.exposure,mul_sub,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  change v.rebateAt (Z j).cut*(Z j).len=_
  rw [rebateAt]
  rw [h0 j hj]
  unfold Z
  ring

theorem sum_floor (hi : i ∈ g.labels P h) :
    across g P h v.rebateAt i ≤ v.part i*(credit a) i := by
  let u := across g P h (firstPart g F) i
  let m := across g P h (splitFee a) i
  let d := across g P h (secondPart g P F) i
  let f := g.fee (g.records h P 0).get univ i
  have h0 : (credit a) i=u+max m (d-f) := by
    unfold u m d
    rw [single_mass,multi_mass a,double_mass];rfl
  obtain ⟨ht,hv⟩ := v.tau_range hi
  rw [v.rebate_value i,h0]
  have hb := sub_le_sub (le_refl d) (freq_bound a hi)
  have hc := mul_le_mul_of_nonneg_left (hb.trans (le_max_right m (d-f))) ht
  have hd := mul_le_mul_of_nonneg_left (le_max_left m (d-f)) (sub_nonneg.mpr hv)
  unfold u m d f at *
  linarith only [hc,hd]

omit [DecidableEq D] [Fintype E] in
theorem regroup (a : Scene g P F h Y T) (f : (V → Bit) → ℚ) :
    sumOver g T (fun _ U => f (Net.tag U)) =
      ∑ i ∈ g.labels P h,across g P h f i := by
  let Z := g.records h P 0
  let u (z : Stamp V) := f z.cut*z.len
  have h1 : sumOver g T (fun _ U => f (Net.tag U)) = (Z.map u).sum :=
    (a.clock.account u).symm
  rw [h1,←Net.sum_get,←sum_fiberwise_of_maps_to
    (g:=g.word Z.get) (t:=g.labels P h) (fun j _ => Net.hits)]
  rfl

theorem whole_refund :
    sumOver g T (fun _ U => v.rebateAt (Net.tag U)) ≤
      ∑ i ∈ g.labels P h,v.part i*(credit a) i := by
  rw [regroup a]
  exact sum_le_sum fun _ hi => v.sum_floor hi


end Board
end Scene
end Season
end Era
end
end R85
