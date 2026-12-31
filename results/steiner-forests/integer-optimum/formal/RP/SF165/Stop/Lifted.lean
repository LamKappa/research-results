import RP.SF165.Stop.Copies

/-! A backwards certificate for any deletion on the retained forest.
It charges expired points by the minimum of their actual analysis
value and the elapsed prize height. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {b t u : ℚ}

namespace Scan
variable {a : Scan V I} {n m : ℕ}

structure Lifted (a : Scan V I) (n : ℕ) (R T : Finset I) : Prop where
  sub : R ⊆ T
  legal : T ⊆ a.edges
  copies : Copies a.side (a.shown n) R T
  pays : ∀ B ⊆ a.names, Apart a.side T B →
    (∑ v ∈ B, min (a.mesh.time n) (a.q v)) + (∑ e ∈ R, a.residual n e) ≤
      (∑ e ∈ T, a.w e) + a.mesh.time n

omit [DecidableEq I] in
theorem prize_step (a : Scan V I) (n : ℕ) (hb : B ⊆ a.names) :
    (∑ v ∈ B, min (a.mesh.time (n+1)) (a.q v)) ≤
      (∑ v ∈ B, min (a.mesh.time n) (a.q v)) + ((B ∩ a.shown n).card:ℚ)*a.mesh.step := by
  have hh : ((B ∩ a.shown n).card:ℚ)*a.mesh.step =
      ∑ v ∈ B, if v ∈ a.shown n then a.mesh.step else 0 := by
    rw [sum_ite_mem,sum_const,nsmul_eq_mul]
  rw [hh,← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  rw [a.mesh.next]
  split
  next h =>
    rw [min_eq_left (shown_iff.mp h).2.le]
    exact min_le_left _ _
  next h =>
    have hm := le_of_not_gt (fun ht => h (shown_iff.mpr ⟨hb hv,ht⟩))
    rw [min_eq_right hm,add_zero]
    exact min_le_right _ _

theorem lifted (h : a.Sound) (n : ℕ) (hr : R ⊆ a.cuts n) :
    ∃ T, a.Lifted n R T := by
  induction n generalizing R with
  | zero =>
    refine ⟨R,Subset.refl _,hr.trans (live_sub _ _),
      fun i hi => ⟨i,hi,fun _ _ => Iff.rfl⟩,?_⟩
    intro B _ _
    rw [Mesh.start,add_zero]
    exact add_le_of_nonpos_left (sum_nonpos (fun _ _ => min_le_left _ _))
  | succ n ih =>
    have hR := hr.trans (a.descending (Nat.le_succ n))
    obtain ⟨J,hj,hcopy⟩ := saturate_with_ids (h.nested.sub (live_sub _ _)) (a.traces n) hR
    obtain ⟨T,ht⟩ := ih hj.small
    have hc := ht.copies.compose (Subset.refl _) hcopy
    refine ⟨T,hj.sub.trans ht.sub,ht.legal,?_,?_⟩
    · intro i hi
      obtain ⟨j,hjj,hq⟩ := hc i hi
      exact ⟨j,hjj,fun _ hv => hq _ (shown_monotone (Nat.le_succ n) a hv)⟩
    intro B hb ha
    have hm : Apart a.side J (B ∩ a.shown n) := by
      intro x hx y hy he
      obtain ⟨hx',hx''⟩ := mem_inter.mp hx
      obtain ⟨hy',hy''⟩ := mem_inter.mp hy
      exact ha _ hx' _ hy' (ht.copies.same hx'' hy'' he)
    have hh : ((B ∩ a.shown n).card:ℚ) ≤ ((J ∩ a.ticks n).card:ℚ)+1 := by
      exact_mod_cast hj.few _ inter_subset_right hm
    have hd : (∑ i ∈ R, a.residual (n+1) i) +
        ((J ∩ a.ticks n).card:ℚ)*a.mesh.step ≤ ∑ i ∈ J, a.residual n i :=
      hj.cost (fun _ hi => residual_nn h (n+1) ((live_sub _ _) hi))
    rw [a.mesh.next]
    have hp := a.prize_step n hb
    rw [a.mesh.next] at hp
    linarith only [hp,hd,ht.pays _ hb ha,mul_le_mul_of_nonneg_right hh a.mesh.step_pos.le]

omit [DecidableEq V] in
/-- All lifted cuts separate the same two exposed sides. -/
theorem split_or (he : ¬(x ∈ s e ↔ y ∈ s e)) (hv : v ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hc : Copies s A {e} T) :
    Same s T v x ∨ Same s T v y := by
  rcases split_pick (R:=∅) (show Same s ∅ x y by simp [Same]) he
    (show Same s ∅ v x by simp [Same]) with h|h
  · exact .inl (hc.same hv hx h)
  exact .inr (hc.same hv hy h)

end Scan

end
end R65.Stop.Cut
