import Candidate.Offline2087.GrowthBill

/-! The critical-state reduction D.1–D.4. It requires one common active
history with the two chargeability and saturation statements. The second
bill is for the actual union, never a convex combination of two separate
tree bounds. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment

theorem d4_scalar (H L Z C P lam Q D low high t : Rat)
    (z : Z ≤ C/2+lam*(P-Q)+D)
    (a : L ≤ 2*(Z-lam*(P-low)))
    (b : H ≤ 2*(Z-lam*(P-high)))
    (lo : 0 < t) (hi : t ≤ 1) (target : (1-t)*low+t*high=Q) :
    (1-t)*L+t*H ≤ C+2*D := by
  have u := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ 1-t by grind)
  have v := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt lo)
  have e := congrArg (fun w => lam*w) target
  grind

variable {V : Type} [DecidableEq V]
structure Critical (vs : List V) (o : V) (p y : V → Rat) (F : Fund V)
    (d : Space V) (D : Rat) (g b : Graph V) (l : List (Segment V))
    (cost : Edge V → Rat) (lam : Rat) : Prop where
  budget : Budget vs o (history l) p lam
  feasible : ∀ e ∈ F, load (history l) e.1 ≤ cost e.1
  home : homeAmount o (history l) ≤ 2*D
  dominates : ∀ e, fare d e ≤ cost e
  perturb : fundCost F cost ≤ price d F+D
  base : Chargeable vs g (absent o g) l cost
  combo : Chargeable vs (extend g b) (absent o (extend g b)) l cost
  removed : Saturated vs o p (history l) lam (absent o g)
  removed' : Saturated vs o p (history l) lam (absent o b)
  tree : attached [o] g
  tree' : attached [o] b
  lower : prize vs p o g < quota vs p y
  upper : quota vs p y ≤ prize vs p o b

variable {vs : List V} {o : V} {p y : V → Rat} {F : Fund V}
    {d : Space V} {D : Rat} {g b : Graph V} {l : List (Segment V)}
    {cost : Edge V → Rat} {lam : Rat}

theorem prize_union (n : ∀ v ∈ vs, 0 ≤ p v) (o : V) (g b : Graph V) :
    prize vs p o b ≤ prize vs p o (extend g b) := by
  apply gain_le n
  intro v _ m
  rcases List.mem_cons.mp m with rfl|k
  · exact .head _
  · apply List.Mem.tail
    apply vertices_monotone _ k
    intro e a
    by_cases t : e ∈ g
    · exact List.mem_append_left _ t
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨a,decide_eq_true t⟩)

theorem d4 (input : RootCuts vs o F y) (zero : p o=0)
    (h : Critical vs o p y F d D g b l cost lam) {t : Rat}
    (lo : 0 < t) (hi : t ≤ 1)
    (eq : (1-t)*prize vs p o g+t*prize vs p o (extend g b)=quota vs p y) :
    (1-t)*sumOn g (fare d)+t*sumOn (extend g b) (fare d) ≤ price d F+5*D := by
  obtain ⟨u,v⟩ := d3_both h.budget h.base h.combo h.removed h.removed'
  have e := d2 input zero h.budget h.feasible
  have h₁ := h.home
  have h₂ := balance o (history l)
  have h₃ := h.perturb
  have z : amount (history l) ≤ fundCost F cost/2+lam*(sumOn vs p-quota vs p y)+2*D := by
    grind
  have c := d4_scalar _ _ _ _ _ _ _ _ _ _ _ z
    (Rat.le_trans (sumOn_mono _ (fun e _ => h.dominates e)) u)
    (Rat.le_trans (sumOn_mono _ (fun e _ => h.dominates e)) v) lo hi eq
  grind

theorem physical (full : ∀ v, v ∈ vs) (n : ∀ v ∈ vs, 0 ≤ p v)
    (input : RootCuts vs o F y) (zero : p o=0) (dia : Diameter d D)
    (h : Critical vs o p y F d D g b l cost lam) :
    Succeeds vs d p o (quota vs p y) (2*price d F+14*D)
      (useTwo vs d p o (quota vs p y) g b) := by
  have high := Rat.le_trans h.upper (prize_union n o g b)
  obtain ⟨u,v,eq⟩ := between h.lower high
  have bound := d4 input zero h u v eq
  have ok := use_two full n dia h.tree h.tree' u v (show quota vs p y ≤ _ by rw [eq];exact Rat.le_refl)
  exact ⟨ok.1,Rat.le_trans ok.2 (by grind)⟩
end Offline2087.Quota
