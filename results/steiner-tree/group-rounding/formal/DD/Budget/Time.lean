import DD.Budget.Extend
import DD.Comparison
import DD.Moments
namespace DD.Clock
open Filter Finset
open scoped Topology
noncomputable section
variable {l r u v : ℝ} {f g : ℝ → ℝ}

theorem Area.open_le (a : Area l r f u) (b : Area l r g v) (h : l ≤ r)
    (q : ∀ t, l < t → t < r → f t ≤ g t) : u ≤ v := by
  obtain ⟨A,ha,rfl⟩ := a
  obtain ⟨B,hb,rfl⟩ := b
  have d (t) : HasDerivAt (fun s => A s-B s) (-f t - -g t) t := (ha t).sub (hb t)
  have m : MonotoneOn (fun s => A s-B s) (Set.Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun t _ => (d t).continuousAt.continuousWithinAt
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(d t).deriv]
      exact sub_nonneg.mpr (neg_le_neg (q t ht.1 ht.2))
  have step : A l - B l ≤ A r - B r := m ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  linarith

theorem Tail.open_le (a : Tail l f u) (b : Tail l g v)
    (h : ∀ t, l < t → f t ≤ g t) : u ≤ v := by
  obtain ⟨F,hF,rfl,hF'⟩ := a
  obtain ⟨G,hG,rfl,hG'⟩ := b
  have ar (t : ℝ) (ht : l ≤ t) : F l - F t ≤ G l - G t :=
    Area.open_le (f:=f) (g:=g) ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩ ht (fun p hp _ => h p hp)
  have ub := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x:=F l)).sub hF') ((tendsto_const_nhds (x:=G l)).sub hG')
    (eventually_atTop.2 ⟨l,ar⟩)
  simpa using ub

theorem rectangle (l r c : ℝ) : Area l r (fun _ => c) (c*(r-l)) := by
  refine ⟨fun s => -c*s,fun x => ?_,by ring⟩
  simpa using (hasDerivAt_id' x).const_mul (-c)
end
end DD.Clock

namespace DD.Budget
open Clock Price
noncomputable section

def dawn (t : ℝ) := 0 < t ∧ t < cut
def dusk (t : ℝ) := cut < t

theorem dawn_rule : Rules dawn (Area 0 cut) := by
  refine ⟨?_,fun h k => h.add k,fun c {_ _} h => h.scale c,?_⟩
  · change Area 0 cut (fun _ => 0) 0
    simpa using rectangle 0 cut 0
  · intro f g a b h k le
    exact h.open_le k cut_pos.le fun t p q => le t ⟨p,q⟩

theorem dusk_rule : Rules dusk (Tail cut) :=
  ⟨Tail.zero,fun h k => h.add k,fun c {_ _} h => h.scale c,fun h k le => h.open_le k le⟩

def am := Classical.choice dawn_rule.extension
def pm := Classical.choice dusk_rule.extension

def early := am.pay
def late := pm.pay

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem early_price (h : Area 0 cut f a) : early f = a := am.agrees h
theorem late_price (h : Tail cut f a) : late f = a := pm.agrees h

theorem early_positive {c : ℝ} (h : ∀ t, dawn t → 0 ≤ f t ∧ f t ≤ c) :
    0 ≤ early f := am.positive (rectangle _ _ c) h

theorem late_positive {c : ℝ} (h : ∀ t, dusk t → 0 ≤ f t ∧ f t ≤ c*p t) :
    0 ≤ late f := pm.positive ((I_formula zero_lt_one).scale c) h

theorem early_le {c : ℝ} (h : ∀ t, dawn t → f t ≤ g t ∧ g t - f t ≤ c) :
    early f ≤ early g := by
  rw [←sub_nonneg,←map_sub]
  exact early_positive (c:=c) fun t ht => ⟨sub_nonneg.mpr (h t ht).1,(h t ht).2⟩

theorem late_le {c : ℝ} (h : ∀ t, dusk t → f t ≤ g t ∧ g t - f t ≤ c*p t) :
    late f ≤ late g := by
  rw [←sub_nonneg,←map_sub]
  exact late_positive (c:=c) fun t ht => ⟨sub_nonneg.mpr (h t ht).1,(h t ht).2⟩

theorem early_ext (h : ∀ t, dawn t → f t = g t) : early f = early g :=
  le_antisymm (early_le (c:=0) fun t a => by simp [h t a])
    (early_le (c:=0) fun t a => by simp [h t a])

theorem late_ext (h : ∀ t, dusk t → f t = g t) : late f = late g :=
  le_antisymm (late_le (c:=0) fun t a => by simp [h t a])
    (late_le (c:=0) fun t a => by simp [h t a])

theorem line_formula (S : (ℝ → ℝ) →ₗ[ℝ] ℝ) (f g : ℝ → ℝ) (c : ℝ) :
    S (fun x => c*f x+g x) = c*S f+S g := by
  change S (c • f + g) = _
  rw [map_add,map_smul,smul_eq_mul]
end
end DD.Budget
