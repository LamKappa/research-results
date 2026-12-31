import RP.SF165.Supply.Campaign
import RP.SF165.Supply.Progress

/-! Static source cuts, geometric constants and the raw-price bound at C21 precision. -/

/- CutoffTop -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Z A S J K : Finset ι} {i j : ι}
    {y b : ι → ℚ} {levels sub bottom : Finset ℚ} {t u c δ γ : ℚ}


namespace RootBand
variable {Ω N h : ℕ} {T : ℚ}

def top (T : ℚ) (Ω j : ℕ) := T/(Ω:ℚ)^j
def missing (Z : Finset ι) (y : ι → ℚ) (T : ℚ) (Ω j : ℕ) :=
  Z.filter fun i => top T Ω (j+1) < y i ∧ y i ≤ top T Ω j

theorem top_pos (hT : 0 < T) (hΩ : 1 ≤ Ω) (n : ℕ) : 0 < top T Ω n := by
  have hp : (1:ℚ) ≤ Ω := by exact_mod_cast hΩ
  unfold top
  positivity

theorem divide (T : ℚ) (Ω j : ℕ) : top T Ω (j+1) = top T Ω j/Ω := by
  rw [top,top,pow_succ,div_mul_eq_div_div]

theorem order (hT : 0 ≤ T) (hΩ : 1 ≤ Ω) : Antitone (top T Ω) := by
  have hp : (1:ℚ) ≤ Ω := by exact_mod_cast hΩ
  exact fun _ _ h => div_le_div_of_nonneg_left hT (by positivity)
    (pow_le_pow_right₀ hp h)

omit [DecidableEq ι] in
theorem miss_disjoint (Z : Finset ι) (y : ι → ℚ) (hT : 0 ≤ T) (hΩ : 1 ≤ Ω)
    {m n : ℕ} (h : m<n) : Disjoint (missing Z y T Ω m) (missing Z y T Ω n) := by
  apply disjoint_left.mpr
  intro i hm hn
  exact (mem_filter.mp hm).2.1.not_ge ((mem_filter.mp hn).2.2.trans (order hT hΩ h))

theorem choose_top (hT : 0 < T) (hΩ : 1 ≤ Ω) (hn : 1 ≤ (N:ℚ)*prec)
    (hy : ∀ i ∈ Z,0 < y i) (hs : ∑ i ∈ Z,y i ≤ T) :
    ∃ j < N,(∑ i ∈ missing Z y T Ω j,y i) ≤ prec*T := by
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint (missing Z y T Ω) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h|h
    · exact miss_disjoint _ _ hT.le hΩ h
    exact (miss_disjoint _ _ hT.le hΩ h).symm
  have hl : (∑ j ∈ range N,∑ i ∈ missing Z y T Ω j,y i) ≤ T := by
    rw [←sum_biUnion hd]
    exact (sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr (fun _ _ => filter_subset _ _))
      (fun _ hi _ => (hy _ hi).le)).trans hs
  have h0 : 0 < N := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hn;norm_num at hn
  by_contra! h
  have ht := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr h0.ne')
    (fun j hj => h j (mem_range.mp hj))
  rw [sum_const,nsmul_eq_mul,card_range,←mul_assoc] at ht
  exact ht.not_ge (hl.trans (le_mul_of_one_le_left hT.le hn))
end RootBand

end
end R65.Supply.Net

/- HighGroup -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Z A S J K : Finset ι} {i j : ι}
    {y b : ι → ℚ} {levels sub bottom : Finset ℚ} {t u c δ γ : ℚ}


namespace RootBand
variable {Ω N h : ℕ} {T : ℚ}

structure Cut (Z : Finset ι) (y : ι → ℚ) (T : ℚ) (Ω N : ℕ)
    (K S : Finset ι) (u : ℚ) : Prop where
  bound : K ⊆ Z
  sub : S ⊆ Z
  separated : Disjoint K S
  large : K.card ≤ Ω^N
  start : 0 < u
  upper : u ≤ T
  total : u*K.card ≤ T
  heads : ∀ i ∈ K,u ≤ y i
  rest : ∀ i ∈ S,y i ≤ u/Ω
  loss : ∑ i ∈ Z \ (K ∪ S),y i ≤ prec*T

theorem large_group (hT : 0 < T) (hΩ : 1 ≤ Ω) (hn : 1 ≤ (N:ℚ)*prec)
    (hy : ∀ i ∈ Z,0 < y i) (hs : ∑ i ∈ Z,y i ≤ T) :
    ∃ K S u,Cut Z y T Ω N K S u := by
  obtain ⟨j,hj,h⟩ := choose_top hT hΩ hn hy hs
  let u := top T Ω j
  let K := Z.filter fun i => u < y i
  let S := Z.filter fun i => y i ≤ top T Ω (j+1)
  have hx := top_pos hT hΩ j
  have hK : u*K.card ≤ T := by
    have h0 : ∑ _ ∈ K,u ≤ ∑ i ∈ K,y i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    rw [sum_const,nsmul_eq_mul,mul_comm] at h0
    exact h0.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ hi _ => (hy _ hi).le)).trans hs)
  have h1 : (K.card:ℚ) ≤ (Ω:ℚ)^j := by
    have ha : 0 < (Ω:ℚ) := by exact_mod_cast (show 0 < Ω from hΩ)
    apply le_of_mul_le_mul_left _ hx
    exact hK.trans_eq (by unfold top;field_simp)
  have hn' : K.card ≤ Ω^j := by exact_mod_cast h1
  refine ⟨K,S,u,filter_subset _ _,filter_subset _ _,?_,
    hn'.trans (Nat.pow_le_pow_right hΩ hj.le),hx,?_,hK,fun i hi => (mem_filter.mp hi).2.le,?_,?_⟩
  · exact disjoint_left.mpr fun i hi hh => (mem_filter.mp hi).2.not_ge
      ((mem_filter.mp hh).2.trans (order hT.le hΩ (Nat.le_succ j)))
  · exact (order hT.le hΩ (Nat.zero_le j)).trans_eq (by simp [top])
  · intro i hi
    unfold u
    rw [←divide]
    exact (mem_filter.mp hi).2
  apply le_trans _ h
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨he,hne⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨he,lt_of_not_ge (fun h => hne (mem_union_right _ (mem_filter.mpr ⟨he,h⟩))),
      le_of_not_gt (fun h => hne (mem_union_left _ (mem_filter.mpr ⟨he,h⟩)))⟩
  exact fun _ hi _ => (hy _ (mem_filter.mp hi).1).le

theorem Cut.trim (h : Cut Z y T Ω N K S u) (hy : ∀ i ∈ Z,0 < y i)
    (h₁ : ∑ i ∈ S \ A,y i ≤ prec*T) :
    ∑ i ∈ Z \ (K ∪ A),y i ≤ 2*prec*T := by
  have hd : Disjoint (Z \ (K ∪ S)) (S \ A) :=
    disjoint_left.mpr fun i hi hh => (mem_sdiff.mp hi).2 (mem_union_right _ (mem_sdiff.mp hh).1)
  have hs : Z \ (K ∪ A) ⊆ Z \ (K ∪ S) ∪ (S \ A) := by
    intro i hi
    simp only [mem_sdiff,mem_union] at hi ⊢
    tauto
  have hv : Z \ (K ∪ S) ∪ (S \ A) ⊆ Z := union_subset sdiff_subset (sdiff_subset.trans h.sub)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ hh _ => (hy _ (hv hh)).le))
  rw [sum_union hd]
  linarith only [h.loss,h₁]
end RootBand

end
end R65.Supply.Net

/- Printed -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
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

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


variable {m k n Ω : ℕ} {pr : V × V → ℚ} {u₀ : ι → ℚ} {v₀ : Finset ι → ℚ}
open R65.Supply.Net.RootBand

structure TrimRule (D₀ M₀ γ R : ℚ) (n N₀ Ω k : ℕ) : Prop where
  limits : Limits M₀ D₀ γ N₀
  steps : 1 ≤ Ω
  reach : 0 < R
  task : n ≤ k
  small : 4*D₀*R*((n:ℚ)+1) ≤ Ω

structure Printed (g : Net V E D) (f : ι → Pouch D) (y u₀ : ι → ℚ)
    (J₂ : Finset ι) (pr : V × V → ℚ)
    (D₀ M₀ γ R : ℚ) (n N₀ Ω k : ℕ) : Prop where
  price : ∀ v : V × V,g.walk univ v.1 v.2 → pr v ≤ Sale.direct g v.1 v.2
  cut : ∀ S ⊆ J₂, ∀ u : ℚ,0 < u → (∀ i ∈ S,y i ≤ u/Ω) →
    ∃ Z ⊆ S, (∑ i ∈ S \ Z,y i) ≤ prec*(∑ i ∈ S,y i) ∧
      ∃ b₀ levels,SideScale Z y b₀ levels γ ∧
      ∀ A : Finset D,A.card ≤ n+Ω^N₀*Grades.width → ∀ T₀ : ℚ,
        (∑ i ∈ Z,y i) ≤ T₀ → u*(g.important A).card ≤ 2*((n:ℚ)+1)*T₀ →
        ∀ Z₁ ⊆ Z,∀ root q,
          Drawing g f y b₀ Z₁ A levels M₀ D₀ (R*(u/Ω)) N₀ root q →
          g.Job pr A k (netDebit u₀ T₀ root levels q Z₁ g)

omit [Fintype V] [DecidableEq E] [Fintype E] in
theorem root_size (ha : A₁.card ≤ n) (hk : Cut ids y T₀ Ω N₀ J₁ Z t)
    (sc : packSize*∑ i ∈ J₁,y i ≤ T₀) (g : Net V E D) (f : ι → Pouch D) :
    (A₁ ∪ Pouch.collected f J₁).card ≤ n+Ω^N₀*Grades.width ∧
      t*(g.important (A₁ ∪ Pouch.collected f J₁)).card ≤ 2*((n:ℚ)+1)*T₀ := by
  have h₁ := (card_union_le A₁ (Pouch.collected f J₁)).trans (Nat.add_le_add ha (Pouch.elements _ _))
  have h₂ := (g.important_bound (A₁ ∪ Pouch.collected f J₁)).trans (Nat.mul_le_mul_left 2 h₁)
  have h₃ : ((g.important (A₁ ∪ Pouch.collected f J₁)).card:ℚ) ≤ 2*((n:ℚ)+J₁.card*packSize) := by
    unfold packSize
    exact_mod_cast h₂
  have h₄ : packSize*(J₁.card*t) ≤ T₀ := by
    have he := sum_le_sum (s:=J₁) (f:=fun _ => t) (g:=y) hk.heads
    rw [sum_const,nsmul_eq_mul] at he
    exact (mul_le_mul_of_nonneg_left he pack_pos.le).trans sc
  exact ⟨h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk.large) _),by
    linarith only [mul_le_mul_of_nonneg_left h₃ hk.start.le,
      mul_le_mul_of_nonneg_left hk.upper (Nat.cast_nonneg (α:=ℚ) n),h₄]⟩

omit [Fintype V] [DecidableEq V] in
theorem TrimRule.budget (w : TrimRule D₀ M₀ γ R n N₀ Ω k)
    (_ht : 0 < t) (hX : t*X₀.card ≤ 2*((n:ℚ)+1)*T₀)
    (hT : 0 ≤ T₀) : (2*D₀*(R*(t/Ω)))*X₀.card ≤ T₀ := by
  have hΩ : 0 < (Ω:ℚ) := by exact_mod_cast (show 0 < Ω from w.steps)
  have hp := zero_lt_one.trans_le w.limits.boost
  have hd := w.reach
  calc
    _ = 2*D₀*R*(t*X₀.card)/Ω := by ring
    _ ≤ _ := (div_le_iff₀ hΩ).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hX (show 0 ≤ 2*D₀*R by positivity),
        mul_le_mul_of_nonneg_right w.small hT])

end Source

end
end R65.Supply.Net

/- Picture -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Z A S J K : Finset ι} {i j : ι}
    {y b : ι → ℚ} {levels sub bottom : Finset ℚ} {t u c δ γ : ℚ}


/-- Constants for a single comparison, independent of the number of layers.
The hidden drawing has cap M, inflation D and lifetime bounded by N waves. -/
structure Gauge where
  M : ℚ
  D : ℚ
  N : ℕ
  dist : 0 < M
  stretch : 1 ≤ D
  count : 1 ≤ (N:ℚ)*prec

namespace Gauge
variable (a : Gauge)

def walk := factor a.D * a.M
def cloud := inflation a.walk a.M a.N
def force := powerLoad a.walk a.N
def lift := (a.walk+prec)*a.N
def contact := a.lift+a.M+a.lift
def tick := a.D*a.contact
def radius := a.lift + a.N*a.tick + 2*a.M
def outer := a.radius + a.cloud
def guard := a.lift+(a.outer+a.D*(2*a.outer))
def zone := a.guard+a.cloud
def spread := 2*a.zone
def danger := a.force*(40*a.D^2*a.zone + 20*a.M)
def density := a.force*(a.D*(2*a.outer)+2*a.M)
def error := a.danger+8*a.radius

theorem D_pos : 0 < a.D := zero_lt_one.trans_le a.stretch
theorem N_pos : 0 < a.N :=
  Nat.pos_of_ne_zero (by intro h;have := a.count;rw [h] at this;norm_num at this)
theorem N_one : (1:ℚ) ≤ a.N := by exact_mod_cast a.N_pos
theorem walk_pos : 0 < a.walk := mul_pos (factor_pos a.stretch) a.dist
theorem cloud_nn : 0 ≤ a.cloud := inflation_nn a.walk_pos.le a.dist.le _
theorem force_nn : 0 ≤ a.force := powload_nn a.walk_pos.le _
theorem lift_pos : 0 < a.lift :=
  mul_pos (add_pos a.walk_pos prec_pos) (Nat.cast_pos.mpr a.N_pos)
theorem contact_pos : 0 < a.contact := add_pos (add_pos a.lift_pos a.dist) a.lift_pos
theorem tick_pos : 0 < a.tick := mul_pos a.D_pos a.contact_pos
theorem radius_pos : 0 < a.radius :=
  add_pos (add_pos a.lift_pos (mul_pos (Nat.cast_pos.mpr a.N_pos) a.tick_pos)) (mul_pos (by norm_num) a.dist)
theorem outer_pos : 0 < a.outer := add_pos_of_pos_of_nonneg a.radius_pos a.cloud_nn
theorem guard_pos : 0 < a.guard :=
  add_pos a.lift_pos (add_pos a.outer_pos (mul_pos a.D_pos (by have := a.outer_pos;positivity)))
theorem zone_pos : 0 < a.zone := add_pos_of_pos_of_nonneg a.guard_pos a.cloud_nn
theorem spread_pos : 0 < a.spread := mul_pos (by norm_num) a.zone_pos
theorem danger_nn : 0 ≤ a.danger := by
  unfold danger
  have := a.force_nn;have := a.zone_pos;have := a.dist
  positivity
theorem density_nn : 0 ≤ a.density := by
  unfold density
  have := a.force_nn;have := a.outer_pos;have := a.dist;have := a.D_pos
  positivity
theorem error_pos : 0 < a.error :=
  add_pos_of_nonneg_of_pos a.danger_nn (mul_pos (by norm_num) a.radius_pos)

theorem tick_big : a.contact ≤ a.tick := le_mul_of_one_le_left a.contact_pos.le a.stretch
theorem wide : a.tick ≤ a.outer := by
  have h := le_mul_of_one_le_left a.tick_pos.le a.N_one
  unfold outer radius
  linarith only [h,a.lift_pos,a.dist,a.cloud_nn]
theorem wide_left : a.lift+a.tick ≤ a.guard := by
  apply add_le_add le_rfl
  exact a.wide.trans (le_add_of_nonneg_right (mul_nonneg a.D_pos.le
    (mul_nonneg (by norm_num) a.outer_pos.le)))
theorem outside : a.outer ≤ a.zone := by
  unfold zone guard
  linarith only [a.lift_pos,a.cloud_nn,mul_pos a.D_pos a.outer_pos]
theorem safe : a.contact ≤ a.spread :=
  a.tick_big.trans (a.wide.trans (a.outside.trans (by unfold spread;linarith only [a.zone_pos])))
end Gauge

end
end R65.Supply.Net

/- PriceNeed -/
namespace R65.Supply.Net
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R67.Net hiding Arm tips headArm tips_sub tips_union tip_iff tips_sep twice observed here entered labelsHere visibleSide sightBill Source Density activeOn inflation powerLoad inflation_nn powload_nn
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

variable {N₀ : ℕ}
namespace Source
variable (a₀ : Source g f A₁ ids y M₀ T₀)


variable {k n Ω : ℕ} {pr : V × V → ℚ} {u₀ : ι → ℚ} {v₀ : Finset ι → ℚ}
  {l₀ : Finset ι → (V × V → ℚ) → Prop}
open R65.Supply.Net.RootBand

def rowOK (g : Net V E D) (f : ι → Pouch D) (A : Finset D) (ids : Finset ι) (u₀ : ι → ℚ)
    (l₀ : Finset ι → (V × V → ℚ) → Prop) (m k : ℕ) (v₀ : Finset ι → ℚ) :=
  ∃ K ⊆ ids,K.card ≤ m ∧ ∀ L,ids \ K ⊆ L → Disjoint K L →
    ∀ pr,l₀ L pr → ∃ I ⊆ ids,g.Job pr (A ∪ Pouch.collected f K) k (v₀ I + ∑ i ∈ K,u₀ i)

omit [DecidableEq D] in
theorem free_tree (h : g.onNames A₁ H) (hc : g.bill H=0)
    (hn : A₁.card ≤ k)
    (ht : ∀ v : V × V,g.walk univ v.1 v.2 → pr v ≤ Sale.direct g v.1 v.2) :
    g.Job pr A₁ k 0 := by
  refine ⟨A₁.image g.ask,⟨?_,card_image_le.trans hn,?_⟩,?_⟩
  · intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact g.lift_walk (h d hd) (subset_univ _)
  · apply sum_nonpos
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact (ht _ (g.lift_walk (h d hd) (subset_univ _))).trans
      (Sale.direct_le ⟨_,h d hd,by rw [hc,mul_zero]⟩)
  intro d hd
  exact g.jobGraph.walk_edge (mem_image_of_mem g.ask hd)

theorem row [Nonempty V] (w : TrimRule D₀ M₀ γ R n N₀ Ω k)
    (ha : A₁.card ≤ n) (he : a₀.Earns u₀ v₀)
    (hdesk : ∀ L pr,l₀ L pr → Printed g f y u₀ L pr D₀ M₀ γ R n N₀ Ω k) :
    rowOK g f A₁ ids u₀ l₀ (Ω^N₀) k v₀ := by
  rcases a₀.T_pos.eq_or_lt with hT|hT
  · refine ⟨∅,empty_subset _,Nat.zero_le _,fun L _ _ pr hp => ⟨∅,empty_subset _,?_⟩⟩
    simp [Pouch.collected]
    have h1 := a₀.on ∅ (empty_subset _)
    simp [Pouch.collected] at h1
    have h2 := (a₀.cost ∅ (empty_subset _)).trans_eq hT.symm
    have h3 := free_tree h1 (le_antisymm h2 (g.bill_nn _)) (ha.trans w.task) (hdesk _ _ hp).price
    have h4 := he ∅ (empty_subset _) ∅
    simp only [inter_empty,g.bill_empty,mul_zero,sum_empty,sub_zero,←hT,add_zero,observed,
      sum_const_zero] at h4
    exact h3.relax (Subset.refl _) le_rfl h4
  obtain ⟨K,S,u,h⟩ := large_group hT w.steps w.limits.age a₀.positive a₀.sum
  refine ⟨K,h.bound,h.large,?_⟩
  intro L hL _ pr hp
  have hsL : S ⊆ L := fun _ hi => hL (mem_sdiff.mpr ⟨h.sub hi,disjoint_right.mp h.separated hi⟩)
  obtain ⟨Z,hZ,hmiss,b₀,levels,hs,hp'⟩ := (hdesk _ _ hp).cut _ hsL u h.start h.rest
  obtain ⟨ha',hX⟩ := root_size ha h (a₀.sum_arms h.bound) g f
  have hz := hZ.trans h.sub
  have hbudget := w.budget h.start hX hT.le
  have hfree := h.trim a₀.positive
    (hmiss.trans (mul_le_mul_of_nonneg_left (a₀.sum_le h.sub) prec_pos.le))
  have hΩ : 0 < (Ω:ℚ) := by exact_mod_cast (show 0 < Ω from w.steps)
  obtain ⟨I,hi,F,q',hg,hq⟩ := a₀.real_offer w.limits hs hz h.bound
    (h.separated.mono_right hZ) (mul_pos w.reach (div_pos h.start hΩ)) hbudget hfree he
  exact ⟨K ∪ I,union_subset h.bound (hi.trans hz),
    (hp' _ ha' _ (a₀.sum_le hz) hX _ hi _ _ hg).relax (Subset.refl _) le_rfl hq⟩

end Source

end
end R65.Supply.Net
