import BOne.PressClosed

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8400
set_option maxHeartbeats 620000
open scoped Classical Topology
namespace BOne.Press
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Energy Finset Filter Filtration

/-! A single compact section suffices to attain pressure. -/
variable {I K : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field K] [Infinite K]
  {s : I → ℝ} {d : ℝ} (f : Tensor K (Option I) →+* NNReal)

def samples (d : ℝ) (s : I → ℝ) : Set ((I → ℝ) × ℝ) :=
  {u | Pos u.1 ∧ cost s u.1 = d ∧ u.2 = profile f u.1}

structure Optimal (f : Tensor K (Option I) →+* NNReal) (d : ℝ) (s x : I → ℝ) (w : ℝ) : Prop
    extends Below f x w where
  norm : cost s x = d
  eq : price f d s = d*Real.log w

variable (hf : Monotone f)
include hf

theorem sample_compact (hs : Pos s) (d : ℝ) : IsCompact (closure (samples f d s)) := by
  let u (i : I) := d/s i
  let M := ∑ i, u i
  let C : Set ((I → ℝ) × ℝ) := Set.Icc (0,0) (u,M)
  have h : samples f d s ⊆ C := by
    rintro ⟨x,w⟩ ⟨hx,he,hw⟩
    change w=profile f x at hw
    subst w
    change Pos x at hx
    change cost s x = d at he
    have hu (i) : x i ≤ u i := by
      rw [show u i=d/s i from rfl,le_div_iff₀ (hs i),mul_comm,←he]
      exact single_le_sum (fun j _ => (mul_pos (hs j) (hx j)).le) (mem_univ _)
    exact ⟨⟨fun i => (hx i).le,(profile_pos hf hx).le⟩,
      ⟨hu,((scaling_polynomial f hf).scale_bound hx).trans
        (sum_le_sum (fun i _ => hu i))⟩⟩
  exact IsCompact.of_isClosed_subset (show IsCompact C from isCompact_Icc)
    isClosed_closure (closure_minimal h isClosed_Icc)

theorem sample_limit {x : I → ℝ} {w : ℝ} (h : (x,w) ∈ closure (samples f d s))
    (hw : 0 < w) : Below f x w ∧ cost s x = d := by
  have he : IsClosed {q : (I → ℝ) × ℝ | cost s q.1=d} :=
    isClosed_eq ((cost_cont s).comp continuous_fst) continuous_const
  have ht : cost s x = d :=
    closure_minimal (fun _ h => h.2.1) he h
  have hn : 0 ≤ x := closure_minimal (s:=samples f d s)
    (fun _ hl i => (hl.1 i).le)
    (isClosed_le (continuous_const (y:=(0:I → ℝ))) continuous_fst) h
  refine ⟨⟨hn,hw,fun y hy => ?_⟩,ht⟩
  by_contra! bad
  let V := {q : (I → ℝ) × ℝ | (∀ i, q.1 i < y i) ∧ profile f y < q.2}
  have hV : IsOpen V := by
    have ho : IsOpen {q : (I → ℝ) × ℝ | ∀ i, q.1 i < y i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((continuous_apply i).comp continuous_fst) continuous_const
    exact ho.inter (isOpen_lt continuous_const continuous_snd)
  obtain ⟨q,⟨hq,hg⟩,hp,_,eq⟩ := (mem_closure_iff.mp h) V hV ⟨hy,bad⟩
  rw [eq] at hg
  exact hg.not_ge ((scaling_polynomial f hf).scale_mono hp fun i => (hq i).le)

theorem optimal (hd : 0 < d) (hs : Pos s) :
    ∃ x w, Optimal f d s x w := by
  have one : Pos (fun _ : I => (1:ℝ)) := fun _ => one_pos
  let u := (d / cost s (fun _ => 1)) • (fun _ : I => (1:ℝ))
  have pu : Pos u := one.scale (div_pos hd (cost_pos hs one))
  have e : (u,profile f u) ∈ samples f d s := ⟨pu,norm_cost hs one d,rfl⟩
  obtain ⟨⟨x,w⟩,h,hmax⟩ := (sample_compact f hf hs d).exists_isMaxOn
    ⟨_,subset_closure e⟩ continuous_snd.continuousOn
  have hw : 0 < w := (profile_pos hf pu).trans_le (hmax (subset_closure e))
  obtain ⟨hx,hn⟩ := sample_limit f hf h hw
  refine ⟨x,w,hx,hn,le_antisymm (price_le _ ?_) (hx.normalized hf hd hs hn)⟩
  intro y hy
  let r := d / cost s y
  have hp := cost_pos hs hy
  have hr : 0 < r := div_pos hd hp
  have hm : profile f (r • y) ≤ w :=
    hmax (subset_closure (show (r • y,profile f (r • y)) ∈ samples f d s from
      ⟨hy.scale hr,norm_cost hs hy d,rfl⟩))
  have he : profile f (r • y) = r*profile f y := (scaling_polynomial f hf).scale_smul hy hr
  rw [he] at hm
  have hh := Real.log_le_log (mul_pos hr (profile_pos hf hy)) hm
  rw [Real.log_mul hr.ne' (profile_pos hf hy).ne'] at hh
  have hv := log_max hd hp (show (0:ℝ)<1 by norm_num)
  rw [Real.log_one,mul_one,mul_zero,zero_sub] at hv
  change -cost s y ≤ d*Real.log r - d at hv
  rw [Multi.widths]
  linarith only [hv,mul_le_mul_of_nonneg_left hh hd.le]

end BOne.Press
