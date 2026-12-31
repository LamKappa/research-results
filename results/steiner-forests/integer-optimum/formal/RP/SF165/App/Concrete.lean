import RP.SF165.App.SettledStop
import RP.SF165.Rate.Certificate

/-! Unconditional conclusions on the deterministic C21 program, together
with the remaining scalar accounting reduction. -/
namespace R65.App
noncomputable section
open R67 Finset
open scoped Classical

def concrete := execute Rate.p3

theorem concrete_bits : Bounded concrete := time Rate.p3 span

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V]
  [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (hg : g.possible)
include hg
theorem valid_at_depth (P : Finset E) (hp : g.free ⊆ P) (j : ℕ) :
    g.completes P (answer g (Orders.order E) (offer Rate.p3 span g) P j) := by
  induction j generalizing P with
  | zero => exact (g.ordinaryUpper hg _ (Orders.listed E) P).1.serves
  | succ j ih =>
    rw [unfold_step]
    let q := offer Rate.p3 span g
    have z := (g.cheapestOf_spec (q P).stop (List.ofFn fun t : R65.Slot Sale.M =>
      (q P).take t ∪ answer g (Orders.order E) q (P ∪ (q P).take t) j)).1
    rcases List.mem_cons.mp z with h|h
    · rw [h]
      exact feasible hg hp Rate.p3 span
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    rw [←hi]
    exact g.completes_add (ih _ (hp.trans subset_union_left))

theorem zero_case (hz : g.opt ∅=0) (j : ℕ) :
    g.bill (answer g (Orders.order E) (offer Rate.p3 span g) g.free j)=0 := by
  apply le_antisymm _ (g.bill_nn _)
  cases j with
  | zero =>
    have h := (g.ordinary_two hg (Orders.order E) (Orders.listed E) g.free).2
    rw [g.free_opt hg,hz,mul_zero] at h
    exact h
  | succ j =>
    have hh := (policy g (Orders.order E) (offer Rate.p3 span g)).le_stop g j g.free
    apply hh.trans
    change g.bill (offer Rate.p3 span g g.free).stop ≤ 0
    rw [offer,dite_eq_right (show ¬Request g g.free from fun he => he.2.2 ((g.opt_zero hg).mp hz))]
    exact (show g.bill ∅=0 from sum_empty).le

omit hg in
theorem delivered (s : Tempo.Source.Sheet) :
    (concrete s=none ↔ ¬∃ A,s.a.graph.serves A) ∧
    ∀ A,concrete s=some A → s.a.graph.serves A ∧ s.a.graph.forest A ∧
      (s.a.graph.opt ∅=0 → s.a.graph.bill A=0) := by
  let G := s.a.core
  let es := Orders.order s.a.ID
  let A := answer G es (offer Rate.p3 span G) G.free (depth Sale.M)
  change (G.finish es A=none ↔ _) ∧ ∀ B,G.finish es A=some B → _
  rw [Net.finish]
  by_cases h : G.possible
  · rw [ite_eq_left h]
    refine ⟨iff_of_false (by simp) (fun ne => ne (s.a.graph.possible_iff.mp (s.a.same_possible.mp h))),?_⟩
    intro B hB
    obtain rfl := Option.some.inj hB
    have hv : G.completes G.free A := valid_at_depth G h _ (Subset.refl _) _
    obtain ⟨hs,hf,hc⟩ := G.prune_all es _ hv (fun e _ => Orders.listed _ e)
    refine ⟨(s.a.same_serves _).mp hs,(s.a.same_forest _).mp hf,?_⟩
    intro hz
    have ha : G.bill A = 0 := zero_case G h ((s.a.same_opt ∅).trans hz) _
    exact le_antisymm (hc.trans ((G.union_le _ _).trans (by rw [G.free_zero,ha,zero_add])))
      (G.bill_nn _)
  rw [ite_eq_right h]
  exact ⟨iff_of_true rfl (fun hv => h (s.a.same_possible.mpr (s.a.graph.possible_iff.mpr hv))),
    fun _ hc => by cases hc⟩

omit hg in
theorem after_billing (he : Ledger.Earns) : Correct (16563/10000) concrete :=
  (remaining Rate.p3 he).1
end
end R65.App
