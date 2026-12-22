import RP.SF167.Activation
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

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
   {rise : ℚ → ℚ} {r₀ : ℕ}

variable {ids : Finset ι} {J₁ J₂ : Finset ι} {f : ι → Pouch D}
    {bands black : Finset ℚ} {C₀ T₀ : ℚ} {A₁ : Finset D} {ν : ι → E → ℚ}

variable {g} [DecidableEq D] {x₀ : Net.Source g f A₁ ids y M₀ T₀}


def powerLoad (κ : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => powerLoad κ n + (1+2*packSize*κ*powerLoad κ n)/prec

theorem powload_nn (h : 0 ≤ κ) (n : ℕ) : 0 ≤ powerLoad κ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [powerLoad]
    have he : 0 < prec := prec_pos
    have := pack_pos
    positivity

def inflation (κ M₀ : ℚ) (n : ℕ) := (n:ℚ)*(M₀+κ)
theorem inflation_nn (h : 0 ≤ κ) (h₀ : 0 ≤ M₀) (n : ℕ) :
    0 ≤ inflation κ M₀ n := by unfold inflation;positivity

def Density (g : Net V E D) (root : Finset E) (levels : Finset ℚ) (q : Rack V E)
    (Z : Finset ι) (f : ι → Pouch D) (y b₀ : ι → ℚ) (M₀ κ : ℚ) (r₀ : ℕ) :=
  ∀ t ∈ levels,∀ U c,g.labelsHere f Z y b₀ t U c ≤
    powerLoad κ r₀ * g.sightBill (raw root (aboveAt levels t) q) U
      (c+inflation κ M₀ r₀*t) (M₀*t)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq ι] [DecidableEq D] in
theorem density_empty (g : Net V E D) (root : Finset E) (levels : Finset ℚ)
    (q : Rack V E) (f : ι → Pouch D) (y b₀ : ι → ℚ) (M₀ κ : ℚ) :
    g.Density root levels q ∅ f y b₀ M₀ κ 0 :=
  by simp [Density,labelsHere,here,powerLoad]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq D] in
theorem labels_union (hd : Disjoint Z₁ Z₂) :
    g.labelsHere f (Z₁ ∪ Z₂) y b₀ t U c =
      g.labelsHere f Z₁ y b₀ t U c + g.labelsHere f Z₂ y b₀ t U c := by
  simp only [labelsHere,here,filter_union]
  exact sum_union (hd.mono (filter_subset _ _) (filter_subset _ _))

theorem load_step {a b d e z : ℚ} (hn : a ≤ powerLoad κ r₀*z)
    (hm : prec*b ≤ d+2*packSize*κ*e) (hf : d ≤ z) (hp : e ≤ powerLoad κ r₀*z) (hk : 0 ≤ κ) :
    a+b ≤ powerLoad κ (r₀+1)*z := by
  have he : 0 < prec := prec_pos
  rw [powerLoad,add_mul,div_mul_eq_mul_div]
  refine add_le_add hn ((le_div_iff₀' he).mpr ?_)
  linarith only [hm,hf,mul_le_mul_of_nonneg_left hp (mul_nonneg pack_pos.le hk)]

omit [Fintype V] in
theorem Source.new_density {q' : Rack V E}
    (a₀ : Source g f A₁ ids y M₀ T₀) (J : Finset ι)
    (h₀ : 0 ≤ M₀) (h₁ : 0 ≤ κ) (hs : SideScale Z y b₀ levels γ)
    (hs' : SideScale Z₁ y b₀ levels γ) (hz : Z ⊆ ids) (hd : Disjoint Z₁ Z)
    (h : ∀ t ∈ levels,g.Fits (q t) (binAt (twice b₀) (tips Z₁) t) (g.endsAt f) (twice y) κ)
    (hold : g.Density root levels q Z₁ f y b₀ M₀ κ r₀)
    (hup : ∀ B,raw root B q ⊆ raw root B q') :
    g.Density root levels q' (Z₁ ∪ a₀.active J (raw root levels q) Z) f y b₀ M₀ κ (r₀+1) := by
  intro t ht U c
  rw [labels_union (hd.mono_right (show a₀.active J (raw root levels q) Z ⊆ Z from filter_subset _ _))]
  have hp := (hs.active _ ht).le
  have hm := mul_nonneg h₀ hp
  let c' := c+inflation κ M₀ (r₀+1)*t
  let w := g.sightBill (raw root (aboveAt levels t) q') U c' (M₀*t)
  have hcomp (d : ℚ) (h : d ≤ c') :
      g.sightBill (raw root (aboveAt levels t) q) U d (M₀*t) ≤ w :=
    sight_mono (hup _) h hm
  have prior (d : ℚ) (hle : d+inflation κ M₀ r₀*t ≤ c') :
      g.labelsHere f Z₁ y b₀ t U d ≤ powerLoad κ r₀*w :=
    (hold _ ht _ _).trans (mul_le_mul_of_nonneg_left (hcomp _ hle) (powload_nn h₁ _))
  have he : c+M₀*t+κ*t+inflation κ M₀ r₀*t=c' := by unfold c' inflation;push_cast;ring
  have hu := (a₀.priced J h₀ hz hs hp (raw root levels q) U c).trans
    (sight_layer h₁ hs' h hm (t:=t))
  refine load_step (prior c ?_) hu (hcomp _ ?_) (prior _ he.le) h₁
  · linarith only [he,hm,mul_nonneg h₁ hp]
  linarith only [he,mul_nonneg h₁ hp,mul_nonneg (inflation_nn h₁ h₀ r₀) hp]

end
end R67.Net
