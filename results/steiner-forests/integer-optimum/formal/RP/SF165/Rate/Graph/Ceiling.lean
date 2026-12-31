import RP.SF165.Rate.Graph.Measured
import RP.SF165.Rate.Graph.Duplex

/-! An arbitrary ceiling for actual public measurements. No hypothesis
about a comparison graph occurs in it. The codomain ranges over finite
binary masks and the test is on the original named coordinates. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {V X E D : Type} [DecidableEq X] [DecidableEq D] [Fintype D] [DecidableEq E]
  {F A P : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {G : Ends X ↥A} {h : ↥A} {g : Net V E D}
  {B I : Finset (Mask D)} {fee : Mask D → ℚ} {w : E → ℚ} {L : ℚ}
  {b : Bid E D} {x : Mask D → ℚ} {μ : Law (Mask D)}

def Ceiling (F : Finset E) (s : E → Mask D) (R : Finset D) (I : Finset (Mask D))
    (fee : Mask D → ℚ) (w : E → ℚ) (L : ℚ) :=
  ∀ U ⊆ I,∀ (n : ℕ) (f : Mask D →ₗ[Bit] Mask (Fin n)),
    Supply.Pins.Measurement.uses R f → faithful f (rows id U) →
    (∑ i ∈ U,fee i)+(∑ e ∈ F,if f (s e)=0 then w e else 0) ≤ L

omit [DecidableEq D] [Fintype D] in
theorem unspent_core {n : ℕ} (f : Mask D →ₗ[Bit] Mask (Fin n))
    (F : Finset E) (s : E → Mask D) (w : E → ℚ) {e : E} (he : e ∈ F) :
    w e*unspent (Supply.Pins.Measurement.core F s f) e = if f (s e)=0 then w e else 0 := by
  by_cases h : f (s e)=0 <;> simp [unspent,Supply.Pins.Measurement.core,h,he]

omit [DecidableEq D] [Fintype D] in
theorem Ceiling.bound (hc : Ceiling F s R I fee w L) (hs : B ⊆ I)
    {n : ℕ} {f : Mask D →ₗ[Bit] Mask (Fin n)} (hu : Supply.Pins.Measurement.uses R f)
    (hf : faithful f (rows id B)) {S : Finset E}
    (he : S=Supply.Pins.Measurement.core F s f) :
    (∑ i ∈ B,fee i)+(∑ e ∈ F,w e*unspent S e) ≤ L := by
  rw [he,sum_congr (rfl : F=F) (g:=fun e => if f (s e)=0 then w e else 0)
    (fun e hi => unspent_core f F s w hi)]
  exact hc B hs n f hu hf

theorem Delivered.price (hb : Delivered g P F s R B b) (hc : Ceiling F s R I fee w L)
    (hs : B ⊆ I) :
    (∑ i ∈ B,fee i)+(∑ e ∈ F,w e*unspent b.buy e) ≤ L := by
  obtain ⟨_,_,hu,hf,he⟩ := hb.measurement
  exact hc.bound hs hu hf he

theorem OnNames.income (a : OnNames g P F s R r x μ)
    (hc : Ceiling F s R I fee w L) (hs : s r ∈ I) :
    fee (s r)+(∑ e ∈ F,w e*(1-x (clip R (s e)))) ≤ L := by
  have ht : μ.avg (fun z => fee (s r)+∑ e ∈ F,w e*unspent (Net.support F s z) e)
      ≤ μ.avg (fun _ => L) := by
    apply μ.mono
    intro j hj
    obtain ⟨hu,hf,he⟩ := a.measurement j hj
    have hp := hc.bound (singleton_subset_iff.mpr hs) hu hf he
    rwa [sum_singleton] at hp
  rw [μ.add,μ.const,μ.const,μ.sums F (fun z e => w e*unspent (Net.support F s z) e)] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  apply sum_congr rfl
  intro e he
  rw [μ.scale,a.unused e he]

theorem View.single_income [Fintype X] (a : View F s R r A G h) (hr : g.Routing P F s)
    (hc : Ceiling F s R I fee w L) (hs : s r ∈ I) :
    fee (s r)+(∑ e ∈ F,w e*(1-tariff G R s h (clip R (s e)))) ≤ L := by
  obtain ⟨_,ha,_⟩ := a.open_bridge hr
  exact ha.income hc hs

end
end R65.Rate.Graph
