import RP.SF167.RealCost
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}


def factor (D₀ : ℚ) := 1+4*D₀

def traced (H : Finset E) (W : Finset (V × V)) (x v u : V) (c : ℚ) :=
  g.shortIn H x v (c - g.metric v u) ∧ (v,u) ∈ W ∧ g.walk univ v u

structure Hangers (H : Finset E) (U : Finset V) (Z : Finset ι) (r : ι → V)
    (m : ι → ℚ) (D₀ : ℚ) (W : Finset (V × V)) : Prop where
  cost : D₀*g.fare W ≤ g.bill H
  traces : ∀ i ∈ Z,∃ u ∈ U,∃ v,g.traced H W (r i) v u (factor D₀*m i)

theorem factor_pos (hD : 1 ≤ D₀) : 0 < factor D₀ := by unfold factor;linarith

theorem hang [Nonempty V] (hD : 1 ≤ D₀) (hw : ∀ i ∈ Z,g.connectedTo H U (r i))
    (hc : ∀ i ∈ Z,∃ v ∈ U,g.within (r i) v (m i)) :
    ∃ W,g.Hangers H U Z r m D₀ W := by
  let w (i : ι) := (2*D₀)*m i
  have hd : 0 < 2*D₀ := by linarith only [hD]
  choose! a ha he using hc
  have hn (i) (hi : i ∈ Z) := (he i hi).nn
  obtain ⟨K,hk⟩ := g.separate_greedy H U r w Z (fun _ hi => mul_nonneg hd.le (hn _ hi))
  let P := K.image fun i => (r i,a i)
  let Q := U.image fun x => (x,x)
  have hp : g.fare P ≤ ∑ i ∈ K, m i :=
    g.cost_pairs (f:=fun i => (r i,a i)) (fun _ hi => he _ (hk.sub hi))
  have hq : g.fare Q = 0 := by
    apply sum_eq_zero
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact g.metric_self x
  refine ⟨P ∪ Q,?_,?_⟩
  · have hb := hk.bound hw
    unfold w at hb
    rw [← mul_sum] at hb
    have hl := g.fare_union P Q
    rw [hq,add_zero] at hl
    linarith only [hb,mul_le_mul_of_nonneg_left (hl.trans hp) hd.le]
  intro i hi
  rcases hk.close i hi with ⟨u,hu,hh⟩|⟨j,hj,hle,hh⟩
  · refine ⟨u,hu,u,hh.mono ?_,mem_union_right _ (mem_image_of_mem _ hu),g.walk_self ..⟩
    rw [g.metric_self]
    unfold factor w
    linarith only [hn _ hi,mul_nonneg hd.le (hn _ hi)]
  have hx := he _ (hk.sub hj)
  refine ⟨a j,ha _ (hk.sub hj),r j,hh.mono ?_,mem_union_left _ (mem_image_of_mem _ hj),hx.raw⟩
  have hv : m j ≤ m i := le_of_mul_le_mul_left hle hd
  unfold factor w at *
  linarith only [hv,hle,g.metric_le hx]

end
end R67.Net
