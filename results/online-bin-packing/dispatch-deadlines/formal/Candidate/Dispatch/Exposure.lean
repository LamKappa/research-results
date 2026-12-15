import Candidate

/-! Two consequences of Any-Fit needed for the literal statements.
The pair inequality used in Lemma 1 is proved, not assumed. A finite
bound witnesses nonemptiness when taking a real infimum in Theorem 3. -/
namespace OBP.Paper
open EF FF

def AnyFit (A : Online) : Prop := Obeys A (fun _ _ _ _ => True)

/-- Only the stated exposure premise. No pairwise load bound is assumed. -/
def OneExposed (A : Online) : Prop :=
  ∀ xs, Valid xs → (A.run xs).Pairwise (AtCut (fun b c =>
    ∀ u, Scale u → Thin u b → Thin u c → False))

theorem any_fit_pairs {A : Online} (h : AnyFit A) {xs} (hv : Valid xs) :
    (A.run xs).Pairwise (AtCut (fun b c => 1 < vol b + vol c)) := by
  -- Positive sizes make the zero cutoff vacuous.
  have micro : Obeys A (Micro 0) := by
    intro x l hx
    have move := h x l hx
    generalize A.run l = bs at move ⊢
    generalize A.run (x::l) = cs at move ⊢
    cases move with
    | fresh _ full => exact .fresh _ full
    | reuse p b q fit _ =>
      exact .reuse p b q fit (fun hs => ((not_lt_of_ge hs) hx.2.2.2.1).elim)
  have prior : Prior (Micro 0) 0 True :=
    fun _ _ _ _ test size => ⟨fun _ => test size,fun hh => (hh trivial).elim⟩
  exact (link_history micro prior hv).imp (fun g t hb hc => (g t hb hc).1)

theorem any_of_choice {A : Online} {f : Choice} (h : Obeys A f) : AnyFit A := by
  intro x l hx
  have move := h x l hx
  generalize A.run l = bs at move ⊢
  generalize A.run (x::l) = cs at move ⊢
  cases move with
  | fresh _ full => exact .fresh _ full
  | reuse p b q fit _ => exact .reuse p b q fit trivial

private theorem group_bound (l : List Marked)
    (pair : l.Pairwise (fun x y => 1 < vol x.bin + vol y.bin)) :
    (l.length:ℝ) ≤ 1 + 2 * weight l := by
  induction l using List.twoStepInduction with
  | nil => simp [weight]
  | singleton x => simpa [weight] using volume_nonneg x.pos
  | cons_cons x y l ih _ =>
    obtain ⟨hx,rest⟩ := List.pairwise_cons.mp pair
    have hxy := hx y (by simp)
    have hi := ih (List.pairwise_cons.mp rest).2
    simp only [List.length_cons,Nat.cast_succ,weight]
    linarith

private theorem total_bound {n : ℕ} {s : Bin} (h : Pack n s) (l : List Marked)
    (ho : l.Pairwise (fun x y => AtCut (fun b c => 1 < vol b + vol c) x.bin y.bin))
    (hm : marks l ≤ s) : (l.length:ℝ) ≤ n + 2 * weight l := by
  induction h generalizing l with
  | nil =>
    cases l with
    | nil => simp [weight]
    | cons x l => simp [marks] at hm
  | @add n s b hf _ ih =>
    obtain ⟨a,c,ha,hc,sa,sc,hl,hw⟩ := split_marks l b s hm
    obtain ⟨_,t,ht⟩ := hf
    have together := mark_prod a t (fun x hx => ht x (Multiset.mem_of_le sa hx))
    have hgroup : a.Pairwise (fun x y => 1 < vol x.bin + vol y.bin) := by
      apply (ho.sublist ha).imp_of_mem
      intro x y hx hy pair
      exact (pair t (together x hx).here (together y hy).here).trans_le
        (add_le_add (x.trunc t) (y.trunc t))
    have hi := ih c (ho.sublist hc) sc
    rw [hl,hw,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith [group_bound a hgroup]

private theorem finite_bound {A : Online} (h : AnyFit A) : Guarantee A 3 0 := by
  intro xs hv
  obtain ⟨l,hl,hm,hw⟩ := mark_all (A.run xs)
    (fun b hb => (A.good hv b hb).1) (by rw [A.contents hv]; exact positive_input hv)
  have ho := any_fit_pairs h hv
  rw [← hl,List.pairwise_map] at ho
  rw [A.contents hv] at hm hw
  have hc := total_bound (opt_pack hv) l ho hm
  rw [cost,← hl,List.length_map]
  linarith only [hc,hw,(opt_pack hv).volume]

theorem strict_ratio {A : Online} (h : AnyFit A) (gap : GapAbove A) :
    (16:ℝ)/7 < sInf {p : ℝ | ∃ C, Guarantee A p C} := by
  obtain ⟨r,hr,bad⟩ := gap
  apply hr.trans_le
  refine le_csInf (s := {p : ℝ | ∃ C, Guarantee A p C}) ⟨3,0,finite_bound h⟩ ?_
  rintro p ⟨C,bound⟩
  by_contra! hp
  obtain ⟨xs,hx,_,hw⟩ := bad C 0
  linarith only [hw,bound xs hx,mul_le_mul_of_nonneg_right hp.le
    (Nat.cast_nonneg (α:=ℝ) (opt xs))]

end OBP.Paper
