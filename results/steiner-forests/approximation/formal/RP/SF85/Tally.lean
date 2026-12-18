import RP.SF85.Coin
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


open Clusters Tracks
abbrev Links (V : Type) := Finset V → Finset V → Prop

def req (a : Scene g P F h Y T) (H : Links V) (i : Mask D) : ℚ :=
  if a.known i ∧ ((owners g P F i).card=1 ∨
      ∃ J K,owners g P F i={J,K} ∧ H J K) then 1 else 0

omit [DecidableEq D] [Fintype E] in
theorem req_ok (a : Scene g P F h Y T) (H : Links V) (i : Mask D) :
    0 ≤ a.req H i ∧ a.req H i ≤ 1 := by unfold req;split <;> norm_num

omit [DecidableEq D] [Fintype E] in
theorem req_full (hb : a.basic i) (H : Links V) : a.req H i = 1 :=
  ite_eq_left ⟨hb.1,.inl hb.2⟩

omit [DecidableEq D] [Fintype E] in
theorem req_pair (hk : a.known i) {H : Links V} (ho : owners g P F i={J,J'})
    (he : H J J') : a.req H i = 1 := ite_eq_left ⟨hk,.inr ⟨J,J',ho,he⟩⟩

def tally (g : Net V E D) (P : Finset E) (h : History E) (s f : Mask D → ℚ) :=
  ∑ i ∈ g.labels P h,f i*s i*g.publicTime P h i

omit tune [DecidableEq D] [Fintype E] in
theorem tallied (hc : ActualClock g P F h Y T) (s f : Mask D → ℚ) :
    sumOver g T (fun _ U => f (word g U)*s (word g U))=tally g P h s f :=
  label_bill hc (fun i => f i*s i)

namespace Board
variable (v : Board a cfg s₀ τ) {Q : Partition V} {Z : Finset (Mask D)} {H : Links V}

def Best (v : Board a cfg s₀ τ) (Q : Partition V) : Prop :=
  Grouped V cfg.b Q ∧ ∀ B,Grouped V cfg.b B → yieldAt a v.full B s₀ ≤ yieldAt a v.full Q s₀

theorem best_exists (hr : room cfg) : ∃ Q,v.Best Q := by
  let good := univ.filter (Grouped V cfg.b)
  have ha : good.Nonempty := ⟨a.baseGroups,mem_filter.mpr ⟨mem_univ _,a.base_fits v.cap hr⟩⟩
  obtain ⟨Q,hq,hmax⟩ := exists_max_image good (fun B => yieldAt a v.full B s₀) ha
  exact ⟨Q,(mem_filter.mp hq).2,fun B hb => hmax B (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩

theorem claim (hQ : a.Matches cfg H Q Z) (hi : i ∈ g.labels P h) (hz : i ∉ Z) :
    a.req H i ≤ a.chance v.full Q i := by
  unfold req
  split
  next h₀ =>
    have ht : together g P F Q i := by
      rcases h₀.2 with he|⟨J,J',ho,he⟩
      · obtain ⟨J,hJ⟩ := card_eq_one.mp he
        exact same_pure hQ.group hJ
      exact hQ.pair hi h₀.1 hz ho he
    rw [chance,ite_eq_left (And.intro h₀.1 (And.intro (v.trained i) ht))]
  exact (a.chance_range _ _ _).1

theorem upper (hQ : a.Matches cfg H Q Z) :
    tally g P h s₀ (a.req H) ≤ yieldAt a v.full Q s₀ + 5*ε*g.bill F := by
  unfold yieldAt
  rw [tallied a.clock]
  have hl : (∑ i ∈ g.labels P h, if i ∈ Z then g.publicTime P h i else 0) ≤ 5*ε*g.bill F := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hQ.admissible]
    exact hQ.loss
  refine le_trans ?_ (add_le_add le_rfl hl)
  unfold tally
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hs := v.prices i hi
  have hv := g.public_nn P h i
  split
  · have h₁ := mul_le_of_le_one_left hs.1 (a.req_ok H i).2
    have h₂ := mul_nonneg (mul_nonneg (a.chance_range v.full Q i).1 hs.1) hv
    exact (mul_le_of_le_one_left hv (h₁.trans (hs.2.trans
      (show R85.J ≤ 1 by norm_num [R85.J])))).trans (le_add_of_nonneg_left h₂)
  next hn =>
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (v.claim hQ hi hn) hs.1) hv

theorem allot {B : Partition V} (hb : v.Best B) (hr : room cfg) (hH : Thin univ H) :
    tally g P h s₀ (a.req H) ≤ yieldAt a v.full B s₀ + 5*ε*g.bill F := by
  obtain ⟨Q,Z,hQ⟩ := a.for_thin hH v.cap hr
  exact (v.upper hQ).trans (add_le_add (hb.2 Q hQ.group) le_rfl)
end Board
end Scene
end Season
end Era
end
end R85
