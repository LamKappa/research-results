module

public import OFT.Account

/-! Translate the late-set gap into the capacity inequality using
the original job release, including jobs already finished online. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι} {w : Pile ι}
  {B : Run ι} {h l : ι → ℤ} {k lo : ℤ} {β : ℕ} {Λ : ℝ} {i j y : ι}

theorem Instance.OK.completed (hs : I.OK s) (b : Feasible I.r I.p B)
    (hi : i ∉ B.jobs I.r s.t) : s.x i ≤ B.y i s.t := by
  rcases le_total (I.r i) s.t with hr|hr
  · have he : B.C i ≤ s.t := le_of_not_gt fun h => hi (Run.mem_jobs.mpr ⟨hr,h⟩)
    rw [(b.hits i _).mpr he];exact hs.le _
  · rw [hs.start _ hr];exact b.nn _ _

theorem Instance.OK.wait_length (hs : I.OK s) (hi : i ∈ (I.stack s).Q) :
    dy ((I.stack s).c i) ≤ I.p i - s.x i := by
  obtain ⟨hm,hf⟩ := Instance.mem_Q.mp hi
  have hx := hs.fit hm
  obtain ⟨he,hd⟩ := hx.fresh (I.pos i) hf
  have hh : ((I.board s).op i).stop ≤ I.p i := hx.finish (I.pos i)
  rw [Cursor.stop_eq] at hh
  exact hd.trans (by linarith)

theorem capacity_cut (hs : I.OK s) (b : Feasible I.r I.p B)
    (a : Account I B β Λ lo s w h l) (hq : w.Q ⊆ (I.stack s).Q)
    (hc : w.c = (I.stack s).c) {v : ℝ} {d : ℕ}
    (hv : delta B s l k ≤ v) (hd : (missed w h l k).card ≤ d) :
    Cut (w.Q \ B.jobs I.r s.t) h k (volumeTo (B.jobs I.r s.t) l Λ (k-1) + v) d := by
  let O := B.jobs I.r s.t
  refine ⟨missed w h l k,hd,?_⟩
  intro R hr hh he
  have hl : R ⊆ late l k := by
    intro i hi
    rw [mem_late]
    exact lt_of_not_ge fun h' => disjoint_left.mp he hi
      (mem_missed.mpr (Or.inr ⟨h',(mem_sdiff.mp (hr hi)).1,hh i hi⟩))
  have point (i : ι) : (if i ∈ R then dy (h i) else 0) ≤
      (B.y i s.t - s.x i) + (if i ∈ O then 2*Λ * dy (l i) else 0) := by
    by_cases hi : i ∈ R
    · obtain ⟨hi',ho⟩ := mem_sdiff.mp (hr hi)
      have hw := hq hi'
      have hf := (Instance.mem_live.mp (Instance.mem_Q.mp hw).1).1
      have hf' : B.C i ≤ s.t := le_of_not_gt fun h' => ho (Run.mem_jobs.mpr ⟨hf,h'⟩)
      have hc' := a.regular.height i hi'
      rw [hc] at hc'
      rw [ite_eq_left hi,ite_eq_right ho,add_zero,(b.hits i _).mpr hf']
      exact (dy_mono hc').trans (hs.wait_length hw)
    · rw [ite_eq_right hi]
      by_cases ho : i ∈ O
      · rw [ite_eq_left ho]
        have hy := a.cap i
        rw [dy_succ] at hy
        linarith [b.nn i s.t]
      · rw [ite_eq_right ho,add_zero]
        exact sub_nonneg.mpr (hs.completed b ho)
  have H := sum_le_sum (s:=late l k) fun i _ => point i
  rw [←sum_filter,sum_add_distrib,←sum_filter,←mul_sum] at H
  have h1 : ((late l k).filter fun i => i ∈ R) = R := by
    ext i;simp only [mem_filter,and_iff_right_of_imp (show i ∈ R → i ∈ late l k from fun h => hl h)]
  have h2 : ((late l k).filter fun i => i ∈ O) = O.filter (fun i => l i ≤ k-1) := by
    ext i
    simp only [mem_filter,mem_late]
    exact ⟨fun e => ⟨e.2,by omega⟩,fun e => ⟨by omega,e.1⟩⟩
  rw [h1,h2] at H
  rw [add_comm]
  exact H.trans (add_le_add hv le_rfl)

theorem Account.cuts (hs : I.OK s) (b : Feasible I.r I.p B)
    (a : Account I B β Λ lo s w h l) (hq : w.Q ⊆ (I.stack s).Q)
    (hc : w.c = (I.stack s).c) (hh : ∀ i ∈ w.Q, lo < h i) :
    Cuts (w.Q \ B.jobs I.r s.t) (B.jobs I.r s.t) h l Λ := by
  intro i hi
  have hm := (mem_sdiff.mp hi).1
  have hl := hh _ hm
  have h1 := (a.safe _ hl).sharp _ hm rfl
  have h2 := a.safe (h i+1) (by omega)
  constructor
  · simpa only [add_zero] using capacity_cut hs b a hq hc h1.1 h1.2.2
  · simpa only [add_sub_cancel_right] using capacity_cut hs b a hq hc h2.cost h2.two

end OFT
