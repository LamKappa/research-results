import DD.Correlation
/-! Removing all clocks covering a specified label set B.
Any increasing failure event on B vanishes if even one such clock rings.
This gives association conditional on none of the common clocks firing. -/
namespace DD.Clock
open Finset
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V} {x : ι → ℝ}
    {t : ℝ} {A B : Finset V} {f g : Finset V → ℝ}

theorem strip (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (t : ℝ)
    (A B : Finset V) (f : Finset V → ℝ)
    (z : ∀ S, Disjoint B S → f S = 0) :
    avg J G x t A f = decay (sigma J G x B) t *
      avg (J.filter fun i => ¬ B ⊆ G i) G x t A f := by
  classical
  induction J using Finset.induction_on generalizing A with
  | empty => simp [sigma]
  | @insert i J hi ih =>
    rw [avg_insert hi,filter_insert]
    by_cases h : B ⊆ G i
    · have zero : avg J G x t (A \ G i) f = 0 := by
        refine (avg_congr (g:=fun _ => 0) ?_).trans avg_zero
        intro S ss
        exact z S (disjoint_left.mpr (fun _ mb ms => (mem_sdiff.mp (ss ms)).2 (h mb)))
      rw [zero,ih A]
      simp only [sigma,sum_insert hi,h,ite_true,not_true_eq_false,ite_false,decay_add]
      ring
    · have hn : i ∉ J.filter (fun i => ¬ B ⊆ G i) := by simp [hi]
      rw [ite_eq_left h, avg_insert hn, ih A, ih (A \ G i)]
      simp only [sigma,sum_insert hi,ite_eq_right h,zero_add]
      ring

theorem joint_fail (hx : ∀ i ∈ J, 0 ≤ x i) (ht : 0 ≤ t)
    (mf : Monotone f) (mg : Monotone g)
    (zf : ∀ S, Disjoint B S → f S = 0) (zg : ∀ S, Disjoint B S → g S = 0) :
    avg J G x t A f * avg J G x t A g ≤
      decay (sigma J G x B) t * avg J G x t A (fun S => f S * g S) := by
  let K := J.filter fun i => ¬ B ⊆ G i
  have p := (decay_pos (sigma J G x B) t).le
  have a : ∀ i ∈ K, 0 ≤ x i := fun i hi => hx i (mem_filter.mp hi).1
  have b := associated (A:=A) (G:=G) a ht mf mg
  have z : ∀ S, Disjoint B S → f S * g S = 0 :=
    fun S h => by rw [zf S h,zero_mul]
  rw [strip _ _ _ _ _ _ f zf, strip _ _ _ _ _ _ g zg,
    strip _ _ _ _ _ _ (fun S => f S * g S) z]
  rw [mul_mul_mul_comm]
  conv => rhs; rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left b (mul_nonneg p p)

theorem clear_unit (hx : ∀ i ∈ J, 0 ≤ x i) (ht : 0 ≤ t) (A B : Finset V) :
    0 ≤ avg J G x t A (clear B) ∧ avg J G x t A (clear B) ≤ 1 := by
  refine ⟨avg_nonneg hx ht (fun S _ => ?_),le_trans ?_ (avg_const (J:=J) (x:=x) (G:=G) (t:=t) (A:=A) 1).le⟩
  · unfold clear;split <;> norm_num
  · refine avg_mono hx ht (fun S _ => ?_)
    unfold clear;split <;> norm_num

theorem miss_chance (h : Cover J G x A) (ht : 0 ≤ t) {a : V} (ha : a ∈ A)
    (hb : a ∈ B) : decay 1 t ≤ 1 - avg J G x t A (clear B) := by
  rw [←mean_miss h ha]
  have u : avg J G x t A (missed a) ≤ avg J G x t A (fun S => 1 - clear B S) := by
    apply avg_mono h.nonneg ht
    intro S _
    by_cases m : a ∈ S
    · have e : ¬ Disjoint B S := fun d => disjoint_left.mp d hb m
      simp [missed,clear,m,e]
    · rw [missed,ite_eq_right m]
      unfold clear;split <;> norm_num
  rwa [avg_sub,avg_const] at u

theorem full_clocks (h : Cover J G x A) (ht : 0 ≤ t)
    (mf : Antitone f) (mg : Antitone g)
    (zf : ∀ S, Disjoint B S → f S = 1) (zg : ∀ S, Disjoint B S → g S = 1) :
    (1-avg J G x t A f)*(1-avg J G x t A g) ≤ decay (sigma J G x B) t *
      (1 - avg J G x t A f - avg J G x t A g + avg J G x t A (fun S => f S*g S)) := by
  have u := joint_fail (G:=G) (A:=A) (B:=B) (f:=fun S => 1-f S) (g:=fun S => 1-g S)
    h.nonneg ht (fun _ _ e => sub_le_sub_left (mf e) _) (fun _ _ e => sub_le_sub_left (mg e) _)
    (fun S d => by rw [zf S d,sub_self]) (fun S d => by rw [zg S d,sub_self])
  have e : (fun S => (1-f S)*(1-g S)) = fun S => 1-f S-g S+f S*g S := by funext;ring
  rwa [e,avg_add,avg_sub,avg_sub,avg_sub,avg_sub,avg_const] at u
end DD.Clock
