import RP.Exchange.Optimum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! An entire rail costs b arms. It visits all the stars in parallel.
This yields one common upper bound for every additional list of terminal pairs. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n : ℕ}
variable (m : ℕ)

abbrev Needs (d b n : ℕ) := Vertex d b n → Vertex d b n → Prop
def Admissible (g : Diagram d b n) (D : Needs d b n) :=
  (∀ u v, g.requested u v → D u v) ∧
  ∀ u v, D u v → ∃ x y, u = terminal x ∧ v = terminal y
def OneClass (d b n : ℕ) : Needs d b n :=
  fun u v => ∃ x y, u = terminal x ∧ v = terminal y

def extraCost (d b n : ℕ) := d*b*(n+2)*(m+1) + b*unitArm m n
def omitArms (i : Rail d) : Finset (Old d b n) := univ.filter fun e => e.1.1 ≠ i

theorem rail_cost (hm : 4 ≤ m) (i : Rail d) :
    fee m (omitArms i) (univ : Finset (Leaf d b n)) = extraCost m d b n := by
  unfold fee bill extraCost
  rw [Fintype.sum_sum_type,add_comm]
  congr 1
  · simp only [kept_new, mem_univ,ite_true,price,Sum.elim_inr,sum_const,card_univ,leaf_size,
      nsmul_eq_mul,Nat.cast_id]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [kept_old,omitArms,mem_filter,mem_univ,true_and,ne_eq,not_not,price,Sum.elim_inl]
  simp [arm_cost m n hm]

namespace Diagram
variable (g : Diagram d b n)
theorem base_admissible : Admissible g g.requested :=
  ⟨fun _ _ h => h,fun _ _ h => by obtain ⟨x,y,hx,hy,_⟩ := h;exact ⟨x,y,hx,hy⟩⟩

theorem full_admissible : Admissible g (OneClass d b n) :=
  ⟨g.base_admissible.2,fun _ _ h => h⟩

theorem attached (i : Rail d) (x : Leaf d b n) :
    g.route (omitArms i) univ (terminal x) root := by
  let y := g.contact (g.supplier x) i
  have he : g.supplier y = g.supplier x := g.supply ..
  have hh : ∀ p : Branch n, (y.1,p) ∉ omitArms i := by simp [omitArms,y]
  have h := g.reverse (g.add_step (R:=omitArms i) (mem_univ y))
  rw [he] at h
  exact Research.PhysicalGraph.Reach.trans _ (g.add_step (mem_univ x))
    (Research.PhysicalGraph.Reach.trans _ h (g.arm_root hh y.2))

theorem extended {D : Needs d b n} (hD : Admissible g D) (i : Rail d) :
    g.graph.Feasible (kept (omitArms i) univ) D := by
  intro u v huv
  obtain ⟨x,y,rfl,rfl⟩ := hD.2 _ _ huv
  exact Research.PhysicalGraph.Reach.trans _ (g.attached i x) (g.reverse (g.attached i y))

theorem old_extended {D : Needs d b n} (hD : Admissible g D) :
    g.graph.Feasible (kept ∅ ∅) D := by
  intro u v huv
  obtain ⟨x,y,rfl,rfl⟩ := hD.2 _ _ huv
  exact g.old_all x y

theorem original {R : Finset (Old d b n)} {A : Finset (Leaf d b n)}
    {D : Needs d b n} (hD : Admissible g D) (hf : g.graph.Feasible (kept R A) D) :
    Required g R A := fun _ _ hu => hf (hD.1 _ _ hu)

def minimum (D : Needs d b n) (P : Research.EdgeSet (Edge d b n)) : Prop :=
    g.graph.Feasible P D ∧ ∀ Q, g.graph.Feasible Q D → bill m P ≤ bill m Q

theorem optimum_exists {D : Needs d b n} (hD : Admissible g D) :
    ∃ P, g.minimum m D P := by
  let Z := univ.filter fun P => g.graph.Feasible P D
  have hp : Z.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,g.old_extended hD⟩⟩
  obtain ⟨P,hP,hm⟩ := exists_min_image Z (bill m) hp
  exact ⟨P,(mem_filter.mp hP).2,fun Q hQ => hm _ (mem_filter.mpr ⟨mem_univ _,hQ⟩)⟩

theorem stars_opt (hm : 4 ≤ m) (hd : 2 ≤ d) : g.minimum m g.requested (kept univ univ) := by
  refine ⟨g.all_stars,fun P => ?_⟩
  obtain ⟨R,A,rfl⟩ := from_edges P
  exact g.optimal m R A hm hd

end Diagram

theorem ratio_nat (hm : 4 ≤ m) (hd : d=10*m) (hn : n+2=2*d) (hb : 0 < b) :
    2*m*extraCost m d b n < m*before m d b n + 3*extraCost m d b n := by
  have he : 2*n+3 + 1 = 4*d := by omega
  have h : 2*m*extraCost m d b n + b*(110*m^3+722*m^2) =
      m*before m d b n + 3*extraCost m d b n + b*(3*m) := by
    unfold extraCost before unitArm
    rw [hn]
    have e : (2*n+3:ℤ) = 4*d-1 := by omega
    zify
    rw [e]
    push_cast [hd]
    ring
  have hl : 3*m < 110*m^3+722*m^2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) m
    omega
  have hh := Nat.mul_lt_mul_of_pos_left hl hb
  omega

theorem ratio_real {ε : ℝ} (hm : 4 ≤ m) (hε : 3 < ε*m)
    (hd : d=10*m) (hn : n+2=2*d) (hb : 0 < b) {q : ℕ} (hq : q ≤ extraCost m d b n) :
    (2-ε)*q < before m d b n := by
  have ht : 2*(m:ℝ)*extraCost m d b n < m*(before m d b n:ℝ) + 3*extraCost m d b n :=
    by exact_mod_cast ratio_nat m hm hd hn hb
  have hp : (0:ℝ) < m := by exact_mod_cast (show (0:ℕ)<m by omega)
  have h : (q : ℝ) ≤ extraCost m d b n := by exact_mod_cast hq
  have hu : 3 ≤ 2*(m:ℝ) := by exact_mod_cast (show 3 ≤ 2*m by omega)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [ht,mul_le_mul_of_nonneg_right hε.le (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]

end
end Exchange
