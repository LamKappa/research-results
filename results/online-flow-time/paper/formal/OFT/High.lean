module

public import OFT.Ledger

/-! At a level at most the running class, reset the cut. Every
released job now has a high tag. The only newly waiting old job
can be the running job itself, promoted at the right endpoint. -/
@[expose] public section

noncomputable section
namespace OFT.Instance.Shift
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {I : Instance ι} {s v : State ι} {w : Pile ι}
  {B : Run ι} {h l : ι → ℤ} {k lo : ℤ} {β : ℕ} {Λ : ℝ} {i j y : ι}
  (e : I.Shift s y v w)

include e

theorem high_delta (b : Feasible I.r I.p B) (hc : k ≤ (I.stack s).c y) :
    delta B v (I.bump s l y) k = 0 := by
  apply sum_eq_zero
  intro i hi
  have hm := mem_late.mp hi
  have hr : s.t < I.r i := by
    by_contra! hn
    rw [bump,ite_eq_left hn] at hm
    exact hc.not_gt ((le_max_right ..).trans_lt hm)
  rw [b.start _ _ (e.releases i hr),e.valid.start _ (e.releases i hr),sub_self]

omit e in
theorem from_old (a : Account I B β Λ lo s (I.stack s) h l)
    (hl : lo < k) (hi : k ≤ I.bump s l y i) : I.r i ≤ s.t := by
  by_contra! hn
  rw [bump,ite_eq_right (not_le.mpr hn),a.later _ hn] at hi
  exact hl.not_ge hi

theorem old_low (a : Account I B β Λ lo s (I.stack s) h l)
    (hl : lo < k) (hi : OldLow w (I.bump s l y) k i) :
    i ∈ (I.stack s).active ∧ (I.stack s).c i < k := by
  have he := e.agree i hi.2.1 (from_old a hl hi.1)
  exact ⟨by rw [stack_active];exact he.1,he.2.trans_lt hi.2.2⟩

theorem high_miss (a : Account I B β Λ lo s (I.stack s) h l)
    (hl : lo < k) (hc : k ≤ (I.stack s).c y)
    (hi : i ∈ missed w (I.mark s lo h y) (I.bump s l y) k) :
    i = y ∨ OldLow w (I.bump s l y) k i := by
  rcases mem_missed.mp hi with he|⟨he,hq,hh⟩
  · exact Or.inr he
  have hr := from_old a hl he
  by_cases hw : i ∈ ((I.stack s).press y).Q
  · right
    refine ⟨he,Pile.mem_active.mpr (Or.inr hq),?_⟩
    rw [(e.wait _ hw).2]
    rw [mark_wait hw,Pile.boost] at hh
    exact (min_lt_iff.mp hh).resolve_right (not_lt.mpr (hc.trans (le_max_right ..)))
  · exact Or.inl ((e.newQ _ hq hw).resolve_right (not_lt.mpr hr))

theorem high (b : Feasible I.r I.p B) (hn : 0 ≤ Λ)
    (a : Account I B β Λ lo s (I.stack s) h l)
    (m : (I.stack s).Move β y) (hb : 2 ≤ β) (hl : lo < k) (hc : k ≤ (I.stack s).c y) :
    Safe B v w (I.mark s lo h y) (I.bump s l y) Λ k := by
  let E := missed w (I.mark s lo h y) (I.bump s l y) k
  have hd : delta B v (I.bump s l y) k = 0 := e.high_delta b hc
  have uniq (i j : ι) (hi : OldLow w (I.bump s l y) k i)
      (hj : OldLow w (I.bump s l y) k j) : j = i := by
    have h1 := e.old_low a hl hi
    have h2 := e.old_low a hl hj
    exact a.regular.unique_low hb m h1.1 (h1.2.trans_le hc) h2.1 (h2.2.trans_le hc)
  refine ⟨hd.le.trans (mul_nonneg hn (dy_pos _).le),uniq,
    fun i _ => hd.le.trans (e.valid.nn i),?_,?_⟩
  · have h1 (j : ι) (hj : j ∈ E.erase y) : OldLow w (I.bump s l y) k j := by
      exact (e.high_miss a hl hc (mem_erase.mp hj).2).resolve_left (mem_erase.mp hj).1
    have h2 : (E.erase y).card ≤ 1 := card_le_one.mpr
      fun i hi j hj => uniq j i (h1 j hj) (h1 i hi)
    have h3 := card_le_card (show E ⊆ insert y (E.erase y) by
      intro j hj;by_cases he : j=y
      · simp [he]
      · exact mem_insert_of_mem (mem_erase.mpr ⟨he,hj⟩))
    exact h3.trans ((card_insert_le ..).trans (Nat.add_le_add_right h2 1))
  · intro j _ hj
    obtain ⟨hw,hh⟩ := mark_old hl hj
    have hno (i : ι) : ¬ OldLow w (I.bump s l y) k i := by
      intro hi
      have hi' := e.old_low a hl hi
      have hf := a.regular.witness hb m hw (hh.le.trans hc) hi'.1
      exact hi'.2.not_ge (hh.ge.trans hf)
    refine ⟨hd.le,hno,?_⟩
    have he : E ⊆ {y} := fun i hi => mem_singleton.mpr
      ((e.high_miss a hl hc hi).resolve_right (hno i))
    exact (card_le_card he).trans (by simp)

end OFT.Instance.Shift
