import RP.SF167.RealRoots
import RP.SF167.Carrier
import RP.SF167.BillLevel
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open Parcel


theorem direct_amount (hs : Supplied g univ W₁) :
    expense (groundPrice g) W₁ = R67.p*g.fare W₁ := by
  rw [expense,fare,mul_sum]
  apply sum_congr rfl
  intro z hz
  simp only [projected,groundPrice,amount,metric,ite_eq_left (hs _ hz)]
  have := R67.p_pos
  field_simp

theorem expense_cap (h : Ruler g q) (hs : Supplied g univ W₁) :
    expense q W₁ ≤ R67.p*g.fare W₁ := by
  rw [←direct_amount hs]
  apply sum_le_sum
  intro z hz
  simp only [projected,groundPrice,ite_eq_left (hs _ hz)]
  exact h.le (hs _ hz)

theorem real_travel (hs : Supplied g univ W₁) (hx : g.pairNet.shortIn W₁ x y c) :
    g.within x y c ∧ g.jobGraph.walk W₁ x y := by
  obtain ⟨K,hk,hw,hc⟩ := hx
  have hK : Supplied g univ K := fun _ h => hs _ (hk h)
  obtain ⟨h1,h2⟩ := (ruler_start g).funded hK hw
  rw [groundPrice,ite_eq_left h1,direct_amount hK] at h2
  obtain ⟨F,hF,hb⟩ := direct_link h1
  exact ⟨⟨_,hF,(le_of_mul_le_mul_left (hb.trans h2) R67.p_pos).trans hc⟩,
    g.jobGraph.lift_walk hw hk⟩

structure Stops (g : Net V E D) (f : ι → Pouch D) (Z : Finset ι)
    (U X : Finset V) (q : V → V → ℚ) (t c : ℚ) where
  site : ι × Arm → V
  links : V → Finset (V × V)
  high : ∀ j ∈ tips Z, site j ∈ U
  mark : ∀ j ∈ tips Z, site j ∈ X
  close : ∀ j ∈ tips Z, g.within (g.endsAt f j) (site j) t
  route : ∀ j ∈ tips Z,g.jobGraph.walk (links (site j)) (g.endsAt f j) (site j)
  clear : ∀ v,Supplied g univ (links v)
  split : ∀ v w,v≠w → Disjoint (links v) (links w)
  total : (∑ v,expense q (links v)) ≤ c

omit [DecidableEq ι] in
theorem stops_exist (hq : Ruler g q) (hs : Supplied g univ W₁)
    (ht : ∀ j ∈ tips Z,g.pairNet.nearRoot W₁ (U ∩ X) (g.endsAt f j) t)
    (hc : expense q W₁ ≤ c) : Nonempty (g.Stops f Z U X q t c) := by
  obtain ⟨s,A,hA,h⟩ := g.pairNet.real_roots (r:=g.endsAt f) (radius:=fun _ => t) ht
  have hall : ∀ v,Supplied g univ (A v) := fun v _ he => hs _ (hA v he)
  have hp (j) (hj : j ∈ tips Z) := real_travel (hall (s j)) (h.access _ hj)
  refine ⟨s,A,fun _ hj => (mem_inter.mp (h.assign _ hj)).1,
    fun _ hj => (mem_inter.mp (h.assign _ hj)).2,
    fun _ hj => (hp _ hj).1,fun _ hj => (hp _ hj).2,hall,h.disjoint,?_⟩
  have hdis : (↑(univ : Finset V) : Set V).PairwiseDisjoint A := fun _ _ _ _ he => h.disjoint _ _ he
  unfold expense
  rw [←sum_biUnion hdis]
  exact (hq.reduce (biUnion_subset.mpr fun v _ => hA v)).trans hc

end
end R67.Net
