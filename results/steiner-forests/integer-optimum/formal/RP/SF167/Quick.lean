import RP.SF167.Cuts

/-! A cheap termination rule, independently proved before either
price pass. It changes no worst-case approximation target. -/
namespace R67.Solver
open Finset
variable {V E D : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (g : Net V E D) {P F : Finset E} {es : List E} {x : E → ℚ}

def pre (es : List E) := g.prune es (g.free ∪ g.ordinaryOut es g.free)
def passes (es : List E) :=
  decide (g.bill (pre g es) ≤ r * g.ordinaryY es g.free)

theorem pre_ok (hg : g.possible) (hall : ∀ i, i ∈ es) :
    g.serves (pre g es) ∧ g.forest (pre g es) := by
  have h := (g.ordinaryUpper hg es hall g.free).1.serves
  obtain ⟨hs,hf,_⟩ := g.prune_all es _ h (fun _ _ => hall _)
  exact ⟨hs,hf⟩

theorem guarded (hg : g.possible) (hall : ∀ i, i ∈ es) (ht : passes g es = true)
    (hc : g.Covers g.free x) :
    g.bill (pre g es) ≤ (33567/20000)*g.value x :=
  (of_decide_eq_true ht).trans (mul_le_mul_of_nonneg_left
    (g.y_cover hg es hall hc) r_pos.le)

theorem cheaper (hg : g.possible) (hall : ∀ i, i ∈ es) (ht : passes g es = true) :
    g.bill (pre g es) ≤ (33567/20000)*g.opt ∅ := by
  rw [← g.free_opt hg]
  exact (of_decide_eq_true ht).trans (mul_le_mul_of_nonneg_left
    (g.y_lower hg es hall g.free) r_pos.le)

theorem fast_zero (hg : g.possible) (hall : ∀ i, i ∈ es) (hz : g.opt ∅=0) :
    passes g es = true ∧ g.bill (pre g es) = 0 := by
  have hc := (g.ordinary_two hg es hall g.free).2
  have h := (g.ordinary_two hg es hall g.free).1
  have hm := (g.prune_all es _ h (fun _ _ => hall _)).2.2
  have hf : g.bill (pre g es)=0 := by
    refine le_antisymm (hm.trans ((g.union_le _ _).trans ?_)) (g.bill_nn _)
    rw [g.free_zero,zero_add]
    rw [g.free_opt hg,hz,mul_zero] at hc
    exact hc
  refine ⟨?_,hf⟩
  apply decide_eq_true
  rw [hf]
  exact mul_nonneg r_pos.le (g.y_nonneg hg es hall g.free)
end R67.Solver
