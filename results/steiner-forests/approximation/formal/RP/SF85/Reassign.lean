import RP.SF85.DoublePressure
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
open Rates (Plan γ N N₅)


def spread (J : Finset V) : Journal V E D := fun r i =>
  if i ∈ smallerRows g P F T J then substitute g P h r i-v.middle i else 0

def thinMove (J : Finset V) : Journal V E D := fun r i =>
  γ*v.netAt (smallerRows g P F T J) i + v.spread J r i

include a in
omit [DecidableEq D] [Fintype E] in
theorem at_epoch (f : Mask D → ℚ) (hr : r ∈ T) :
    (∑ U ∈ g.active r.old,f (word g U)*r.len) =
    ∑ i ∈ g.labels P h,f i*(events g r i*r.len) := by
  rw [←sum_fiberwise_of_maps_to (g:=word g) (t:=g.labels P h)
    (fun _ hu => appears_public a.clock hr hu)]
  apply sum_congr rfl
  intro i _
  have he (U) (hu : U ∈ showing g r i) : f (word g U)*r.len=f i*r.len := by
    rw [(mem_filter.mp hu).2]
  change (∑ U ∈ showing g r i,f (word g U)*r.len) = _
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,events]
  ring

theorem matched (J : Finset V) : solvent g P F T J (v.spread J) := by
  have h₀ (r) (_ : r ∈ T) (U) (_ : U ∈ g.active r.old)
      (hn : J ∉ owners g P F (word g U)) : v.spread J r (word g U)=0 := by
    apply ite_eq_right
    intro h
    exact hn (by rw [(other_pure a h).2];simp)
  rw [solvent,all_columns g P F J _ h₀,sumOver,
    sum_congr rfl (fun r hr => at_epoch (a:=a) (v.spread J r) hr),sum_comm]
  apply sum_nonpos
  intro i hi
  by_cases hm : i ∈ smallerRows g P F T J
  · simp only [spread,ite_eq_left hm,sub_mul,sum_sub_distrib,←mul_sum]
    rw [← use_time a.clock,sub_nonpos]
    exact v.distribution hi
  simp [spread,hm]

theorem thin_fair (J : Finset V) : solvent g P F T J (v.thinMove J) :=
  ((v.balance (rest_origin a J)).mul Rates.γpos.le).add (v.matched _)

end Board
end Scene
end Season
end Era
end
end R85
