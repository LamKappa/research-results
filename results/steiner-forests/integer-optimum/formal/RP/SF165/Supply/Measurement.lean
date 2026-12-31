import RP.SF165.Supply.Seeds
import RP.SF165.Supply.Ordinary
import RP.SF167.LimitedGraph

/-! Lift any linear collection of pivot-coordinate measurements to the
actual star registration and its physical support. The codomain can be
any binary module and is used only in the comparison. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R67.Era (count parent_part)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)

variable {a : Batch g P F h Y T s b full H}

variable {Z : Finset E} {go : Bool} {d₀ : D}

namespace Measurement
variable {X : Type} [AddCommGroup X] [Module Bit X]
    {M : Mask D →ₗ[Bit] X} {N : Mask D →ₗ[Bit] X}

def core (F : Finset E) (v : E → Mask D) (M : Mask D →ₗ[Bit] X) :=
  F.filter fun e => M (v e)≠0
def uses (R : Finset D) (M : Mask D →ₗ[Bit] X) :=
  ∀ z, silentOn R z → M z=0

section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D] [Fintype D]

omit q₀ in
theorem uses.equal (h : uses R M) {x y : Mask D} (he : ∀ d ∈ R,x d=y d) : M x=M y := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  exact h _ fun _ hd => sub_eq_zero.mpr (he _ hd)

omit q₀ [DecidableEq E] in
theorem uses.path (h : uses R M) (v : E → Mask D) (F : Finset E) :
    core F v M ⊆ support F v R := by
  intro e he
  obtain ⟨he,hv⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨he,?_⟩
  by_contra! hn
  exact hv (h _ hn)

omit q₀ [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem routing {v : E → Mask D} (hr : g.Routing P F v) {l : V → Bit}
    (hl : g.closed P l) :
    g.sig l=∑ e ∈ F,g.jump l e • v e := by
  funext d
  rw [hr _ hl,Finset.sum_apply]
  rfl

omit q₀ [Fintype V] [DecidableEq V] in
theorem detects {v : E → Mask D} (hr : g.Routing P F v)
    (hR : uses R M) (hf : faithful M (rows id B)) :
    Identifies g P (core F v M) R B := by
  refine Identifies.of_measure M (fun _ _ h => hR.equal h) hf ?_
  intro l hl
  obtain ⟨hp,hk⟩ := g.closed_union.mp hl
  rw [routing hr hp,map_sum]
  apply sum_eq_zero
  intro e he
  rw [map_smul]
  by_cases hm : M (v e)=0
  · rw [hm,smul_zero]
  have hx : g.jump l e=0 := sub_eq_zero.mpr (hk _ (mem_filter.mpr ⟨he,hm⟩))
  rw [hx,zero_smul]

end

omit q₀ [QCode V] [QCode E] [QCode D] [Fintype D] in
theorem clipped (R : Finset D) (M : Mask D →ₗ[Bit] X) : uses R (M.comp (Guard.clip R)) := by
  intro z hz
  have he : Guard.clip R z=Guard.clip R 0 := (Guard.clip_eq _).mpr hz
  rw [LinearMap.comp_apply,he,map_zero,map_zero]

variable {K : Type}
def family (m : K → Mask D) : Mask D →ₗ[Bit] (K → Bit) where
  toFun z k := R67.pair z (m k)
  map_add' := by
    intro x y
    funext k
    simp [R67.pair,add_mul,sum_add_distrib]
  map_smul' := by
    intro a x
    funext k
    simp [R67.pair,mul_sum,mul_assoc]

omit q₀ [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem masks {m : K → Mask D} (h : ∀ k,∀ d,d ∉ R → m k d=0) :
    uses R (family m) := by
  intro z hz
  funext k
  change (∑ d,z d*m k d)=0
  apply sum_eq_zero
  intro d _
  by_cases hd : d ∈ R
  · rw [hz _ hd,zero_mul]
  rw [h _ _ hd,mul_zero]

end Measurement

namespace Ordinary
variable {names : Finset V → Finset D}
    {X : Type} [AddCommGroup X] [Module Bit X]
    {M : Mask D →ₗ[Bit] X}

omit [QCode V] [QCode E] [QCode D] in
theorem relay (u : Ordinary c s b names)
    (hb : B ⊆ g.labels P h)
    (hM : Measurement.uses (names J) M)
    (hf : faithful M (rows id B))
    (hz : Z ⊆ tree g P F J)
    (hd : ∀ e ∈ Z,M (c.paths e)=0)
    (hw : Witnessed g T (names J) Z) :
    Relay c J s b (names J) B (Measurement.core F c.paths M) Z := by
  refine ⟨u.books,u.owner J,u.small J,u.fit J,hb,Measurement.detects c.routing hM hf,
    hM.path _ _,hz,disjoint_left.mpr ?_,hw⟩
  exact fun _ he h => (mem_filter.mp he).2 (hd _ h)

end Ordinary
end
end R65.Supply.Pins
