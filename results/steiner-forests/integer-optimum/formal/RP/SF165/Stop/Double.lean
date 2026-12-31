import RP.SF165.Stop.Survival
import RP.SF165.Stop.Vacant
import Mathlib.Algebra.BigOperators.Intervals

/-! The double-cut suffix bound, with the endpoint at the actual
second prize. The argument allows any number of distinct periods of
vacancy at the same physical point. -/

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

def blank (a : Scan V I) (x : V) (n : ℕ) := Twin a.side (a.cuts n) (a.active n) x

def reserve (a : Scan V I) (x : V) (b : ℚ) (n : ℕ) (R : Finset I) :=
  net a.side a.names x (a.real n) (b-a.mesh.time n) (a.residual n) R

theorem back (h : a.Sound) (hx : x ∈ a.names)
    (hq : a.mesh.time n ≤ a.q x) (hp : ∀ v ∈ a.names, v ≠ a.root → a.p v ≤ a.mesh.time n)
    (hm : m ≤ n) :
    ∃ R ⊆ a.cuts m, (∑ j ∈ Ico m n, if a.blank x j then a.mesh.step else -a.mesh.step) ≤
      a.reserve x (a.mesh.time n) m R := by
  induction hm using Nat.decreasingInduction with
  | self =>
    refine ⟨∅,empty_subset _,?_⟩
    rw [Ico_self,sum_empty,reserve,net,no_gain,extra,sub_self,
      min_eq_left (peak_nn ..),sub_zero]
  | of_succ m hmn ih =>
    obtain ⟨R,hr,hc⟩ := ih
    have hxt : x ∈ a.shown m :=
      shown_iff.mpr ⟨hx,(a.mesh.rising hmn).trans_le hq⟩
    have hb : a.mesh.step ≤ a.mesh.time n - a.mesh.time m := by
      rw [le_sub_iff_add_le,add_comm,← a.mesh.next]
      exact a.mesh.rising.monotone hmn
    have hu : a.mesh.time n - a.mesh.time m ≤ peak (a.real m) a.names :=
      (sub_le_sub (hq.trans (h.prize _ hx).2.2) le_rfl).trans (le_peak _ h.head)
    have hv (i) (hi : i ∈ a.cuts m) :
        0 ≤ cutPrice (a.residual m) a.mesh.step (a.ticks m) i :=
      residual_nn h (m+1) ((live_sub _ _) hi)
    have hsub : R ⊆ a.cuts m := hr.trans (a.descending (Nat.le_succ m))
    obtain ⟨T,ht,hh⟩ := vacancy_step (h.nested.sub (live_sub _ _)) hsub (a.traces m)
      hxt (true_shown h _) a.mesh.step_pos.le hb hu
      (r:=a.root) (fun _ ha he => sub_le_sub (hp _ ha he) le_rfl) hv
    have hs : a.reserve x (a.mesh.time n) (m+1) R +
        (if a.blank x m then a.mesh.step else -a.mesh.step) ≤
        a.reserve x (a.mesh.time n) m T := by
      rw [reserve,real_next,next,a.mesh.next,← sub_sub]
      exact hh
    refine ⟨T,ht,?_⟩
    rw [sum_eq_sum_Ico_succ_bot hmn,add_comm]
    exact (add_le_add hc le_rfl).trans hs

theorem double_cut (h : a.Sound) (hx : x ∈ a.names)
    (hq : a.mesh.time n ≤ a.q x) (hp : ∀ v ∈ a.names, v ≠ a.root → a.p v ≤ a.mesh.time n)
    (hm : m ≤ n) :
    2*(∑ j ∈ Ico m n, a.mesh.step * mark (a.blank x j)) ≤
      a.mesh.time n - a.mesh.time m := by
  obtain ⟨R,hr,hc⟩ := back h hx hq hp hm
  have h0 : a.reserve x (a.mesh.time n) m R ≤ 0 :=
    sub_nonpos.mpr ((stable h _ _ hr).trans
      (extra_nn _ _ _ _ (sub_nonneg.mpr (a.mesh.rising.monotone hm)) _))
  have he (j : ℕ) : (if a.blank x j then a.mesh.step else -a.mesh.step) =
      2*(a.mesh.step * mark (a.blank x j)) - a.mesh.step := by
    by_cases hv : a.blank x j <;> simp [mark,hv]
    ring
  rw [sum_congr rfl (fun j _ => he j),sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hm] at hc
  rw [Mesh.time,Mesh.time]
  linarith only [hc,h0]

end Scan

end
end R65.Stop.Cut
