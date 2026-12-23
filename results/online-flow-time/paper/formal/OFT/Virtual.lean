module

public import OFT.Shadow
public import OFT.Lists

/-! Operation-SRPT implemented by a single online rule, with an
arbitrary finite collection of increasing or constant operation chains. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical ENNReal
variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι} {m : ℕ}
  {i j : ι} {f : ι ↪ ℕ} {A B : Run ι}

theorem named_nearest_min (he : pull nearest f (I.board s) = some i) (hj : j ∈ I.live s) :
    ((I.board s).op i).stop - s.x i ≤ ((I.board s).op j).stop - s.x j := by
  have hi := (pull_sound nearest_sound f _).2 _ he
  have he' := pull_eq nearest_sound (I.board s) f
  rw [he,Option.map_some] at he'
  have hj' : j ∈ (I.board s).live := hj
  have h := ((nearest_spec _).2 _ he'.symm).2 (f j) ((mem_map' f).mpr hj')
  rwa [Board.name_op f hi,Board.name_op f hj',Board.name_x f hi,Board.name_x f hj',
    Instance.x_at hi,Instance.x_at hj] at h

theorem named_nearest_stable (I : Instance ι) (f : ι ↪ ℕ) : Stable I (pull nearest f) := by
  intro s a u v e ha hv hu
  have hl := (e.between hv hu).1
  have hs := pull_sound nearest_sound f
  cases a with
  | none => exact hs.rest (hl.trans (e.idle rfl))
  | some i =>
    have hn : i ∈ I.live (s.next (some i) v) := hl.symm ▸ e.active rfl
    cases he : pull nearest f (I.board (s.next (some i) v)) with
    | none =>
      have hh := (hs _).1 he
      rw [Instance.board_live] at hh
      simp [hh] at hn
    | some j =>
      by_cases hh : j=i
      · rw [hh]
      have hj : j ∈ I.live s := hl ▸ (hs _).2 j he
      have h := named_nearest_min he hn
      rw [(e.between hv hu).2.1] at h
      simp only [State.next,inc_same,inc_miss (by simp [Ne.symm hh] : some i ≠ some j)] at h
      linarith [named_nearest_min ha hj]

theorem Instance.Step.virtual_step {a : Option ι} {u : ℝ} (e : I.Step s a u)
    (hm : ∀ i, (I.g i).length ≤ m) (hg : ∀ i, Rising (I.g i))
    (he : pull nearest f (I.board s) = a) :
    ShortStep (I.vr m) (I.vp m) (I.project m s) (I.project m (s.next a u)) := by
  have hx (j : ι) : s.x j ≤ (s.next a u).x j :=
    le_add_of_nonneg_right (inc_nn _ _ (sub_nonneg.mpr e.lt.le))
  refine ⟨e.lt.le,fun j => e.releases j.1,?_,e.ok.project_upper _,
    fun j => slice_mono (I.pos _) _ (hx j.1),?_⟩
  · intro j hj
    change slice (I.g j.1) ((s.next a u).x j.1) j.2 = 0
    rw [e.next_ok.start _ hj,slice_zero (I.pos _)]
  · cases a with
    | none =>
      apply Or.inl
      exact eq_empty_of_forall_notMem fun j hj =>
        notMem_empty _ (e.idle rfl ▸ e.ok.living_parent (m:=m) hj)
    | some i =>
      have hi := e.active rfl
      let k : Fin m := ⟨I.index s i,e.ok.index_lt hm hi⟩
      have hf := e.ok.fit hi
      refine Or.inr ⟨(i,k),⟨e.ok.live_slice hi k.isLt,?_⟩,?_⟩
      · intro j hj
        have hm' := e.ok.living_parent (m:=m) hj
        exact hf.gap.le.trans ((named_nearest_min he hm').trans
          ((e.ok.fit hm').smallest (I.pos _) (hg _) (k:=j.2) (mem_alive.mp hj).2))
      · have hh := hf.runs (hx i) (e.remains rfl)
        have ht : (s.next (some i) u).x i - s.x i = u-s.t := by simp [State.next]
        rw [ht] at hh
        exact hh

theorem virtual_dominance (h : Reach I (pull nearest f) s) (b : Feasible I.r I.p B)
    (hm : ∀ i, (I.g i).length ≤ m) (hg : ∀ i, Rising (I.g i)) :
    Dominates (I.vr m) (I.vp m) (I.virtualY m B) (I.project m s) := by
  have hp := Instance.virtual_service b hm
  induction h with
  | init => rw [Instance.project_zero];exact dominates_zero hp (fun j => I.rn j.1)
  | more _ e he ih => exact (e.virtual_step hm hg he).next hp ih

theorem virtual_pointwise (a : Executes I (pull nearest f) A) (b : Feasible I.r I.p B)
    (hm : ∀ i, (I.g i).length ≤ m) (hg : ∀ i, Rising (I.g i)) (t : ℝ) :
    A.queue I.r t ≤ (m:ℝ)*B.queue I.r t := by
  rcases lt_or_ge t 0 with ht|ht
  · have he : A.jobs I.r t = ∅ := eq_empty_of_forall_notMem fun i hi =>
      ht.not_ge ((I.rn i).trans (Run.mem_jobs.mp hi).1)
    rw [Run.queue,he,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (B.queue_nonneg ..)
  have h := a.reach t ht
  have hd := (virtual_dominance h b hm hg).count (h.ok.project_upper _)
    (Instance.virtual_service b hm)
  have hh : (I.live (atTime A.y t)).card ≤ m*(I.live (atTime B.y t)).card :=
    (h.ok.count_lb hm).trans (hd.trans ((Instance.at_ok b ht).count_ub m))
  rw [Run.queue,Run.queue,Instance.jobs_eq a.feasible,Instance.jobs_eq b]
  exact_mod_cast hh

theorem virtual_bound (a : Executes I (pull nearest f) A) (b : Feasible I.r I.p B)
    (hm : ∀ i, (I.g i).length ≤ m) (hg : ∀ i, Rising (I.g i)) :
    A.flow I.r ≤ (m:ℝ)*B.flow I.r :=
  flow_compare a.feasible b _ (Filter.Eventually.of_forall (virtual_pointwise a b hm hg))

end OFT
