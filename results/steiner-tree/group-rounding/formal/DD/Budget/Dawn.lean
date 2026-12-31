import DD.Budget.Clock
import DD.Budget.Powers
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.Compact

namespace DD.Budget
open Clock Price
noncomputable section

theorem early_bound {f : ℝ → ℝ} (h : Continuous f) (q : ∀ t, dawn t → 0 ≤ f t) :
    0 ≤ early f := by
  obtain ⟨z,_,m⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=Price.cut)).exists_isMaxOn
    (Set.nonempty_Icc.mpr cut_pos.le) h.continuousOn
  exact early_positive (c:=f z) fun t ht => ⟨q t ht,m ⟨ht.1.le,ht.2.le⟩⟩

theorem compare {f g : ℝ → ℝ} (h : Continuous f) (k : Continuous g)
    (u : ∀ t, dawn t → f t ≤ g t) :
    early f ≤ early g := by
  rw [←sub_nonneg,←map_sub]
  exact early_bound (k.sub h) fun t ht => sub_nonneg.mpr (u t ht)

@[fun_prop] theorem decay_cont (a : ℝ) : Continuous (decay a) := by
  unfold decay; fun_prop
@[fun_prop] theorem p_cont : Continuous p := decay_cont _
@[fun_prop] theorem q_cont : Continuous q := continuous_const.sub p_cont
@[fun_prop] theorem dn_cont (i j : ℕ) : Continuous (density i j) := by
  unfold density;fun_prop

variable {V ι : Type} [DecidableEq V] (A : World V ι)

@[fun_prop] theorem mean_cont {f : ℝ → Finset V → ℝ}
    (h : ∀ S, Continuous (fun t => f t S)) :
    Continuous (fun t => A.mean t (f t)) := by
  change Continuous (fun t => avg A.J A.G A.x t A.U (f t))
  unfold avg coeff
  fun_prop

@[fun_prop] theorem fixed_cont (f : Finset V → ℝ) :
    Continuous (fun t => A.mean t f) :=
  mean_cont (f:=fun _ => f) A (fun _ => continuous_const)
end
end DD.Budget
