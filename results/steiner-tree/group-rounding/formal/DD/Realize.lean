import DD.Connect
import DD.Port
/-! A single arithmetic interface for early and late prices. The table
stores only numbers. We build a genuine support for whichever of the
three modes is used. An impossible state is never read at price ≥ R. -/
namespace DD
open KSum KSum.Physical KSum.Normalize Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {c : E → ℝ} {R : ℝ} {A B M N U : Finset V} {u v : V} {a b : Port}

structure Decodes (G : Network V E) (c : E → ℝ) (R : ℝ)
    (u : V) (A M : Finset V) (a : Port) : Prop where
  lawful : a.lawful
  opened : a.o < R → Access G c A (insert u M) a.o
  closed : a.c < R → Access G c A M a.c
  service : a.s < R → Access G c (insert u A) M a.s

namespace Decodes
theorem beside (p : Decodes G c R v A M a) (q : Decodes G c R v B N b)
    (hc : ∀ e, 0 ≤ c e) (h : a.o+b.s < R) :
    Access G c (insert v (A ∪ B)) (M ∪ N) (a.o+b.s) :=
  (p.opened (by linarith [q.lawful.s0])).discharge
    (q.service (by linarith [p.lawful.1])) hc

theorem join (p : Decodes G c R v A M a) (q : Decodes G c R v B N b)
    (hc : ∀ e, 0 ≤ c e) :
    Decodes G c R v (A ∪ B) (M ∪ N) (a.join b) := by
  have service (h : (a.join b).s < R) :
      Access G c (insert v (A ∪ B)) (M ∪ N) (a.join b).s := by
    change min (a.s+b.o) (a.o+b.s) < R at h
    change Access _ _ _ _ (min (a.s+b.o) (a.o+b.s))
    rcases le_total (a.s+b.o) (a.o+b.s) with le|le
    · rw [min_eq_left le,add_comm,union_comm A,union_comm M]
      apply q.beside p hc
      rwa [min_eq_left le,add_comm] at h
    · rw [min_eq_right le]
      exact p.beside q hc (by rwa [min_eq_right le] at h)
  refine ⟨p.lawful.join q.lawful,?_,?_,service⟩
  · intro h
    change a.o + b.o < R at h
    have z := (p.opened (by linarith [q.lawful.1])).parallel
      (q.opened (by linarith [p.lawful.1])) hc
    exact z.mono (Subset.refl _) (by intro t ht; simp at ht ⊢; tauto) le_rfl
  · intro h
    change min (a.c+b.c) (a.join b).s < R at h
    change Access _ _ _ _ (min (a.c+b.c) (a.join b).s)
    rcases le_total (a.c+b.c) (a.join b).s with le|le
    · rw [min_eq_left le] at h ⊢
      exact (p.closed (by linarith [q.lawful.c0])).parallel
        (q.closed (by linarith [p.lawful.c0])) hc
    · rw [min_eq_right le] at h ⊢
      exact (service h).mono (subset_insert ..) (Subset.refl _) le_rfl

theorem edge (p : Decodes G c R v A M a) {w : ℝ} (e : Route G c u v w)
    (hc : ∀ i, 0 ≤ c i) (hw : 0 ≤ w) : Decodes G c R u A M (a.edge w) := by
  refine ⟨p.lawful.edge hw, ?_, p.closed, ?_⟩
  · intro h
    change min a.c (a.o+w) < R at h
    change Access _ _ _ _ (min a.c (a.o+w))
    rcases le_total a.c (a.o+w) with le|le
    · rw [min_eq_left le] at h ⊢
      exact (p.closed h).mono (Subset.refl _) (subset_insert ..) le_rfl
    · rw [min_eq_right le] at h ⊢
      exact (p.opened (by linarith)).raiseOpen e hc
  · intro h
    change a.s+w < R at h
    exact (p.service (by linarith)).raiseService e hc
end Decodes

namespace Twig
variable {t : BTree V}
theorem real (hc : ∀ i, 0 ≤ c i) (hr : 0 < R) (ht : t.Nonneg)
    (route : t.Routed (Route G c)) (U : Finset V) :
    Decodes G c R t.root (labels t ∩ U) (labels t \ U) (table R U t) := by
  induction t with
  | tip v =>
    by_cases h : v ∈ U
    · rw [table,ite_eq_left h]
      refine ⟨by simp [Port.lawful,hr.le],fun _ => .free ?_,fun e => (lt_irrefl _ e).elim,
        fun e => (lt_irrefl _ e).elim⟩
      simp [BTree.root]
      exact Subset.trans inter_subset_left (singleton_subset_iff.mpr (mem_insert_self ..))
    · rw [table,ite_eq_right h]
      have ll : labels (.tip v) ∩ U = ∅ := by simp [h]
      have rr : labels (.tip v) \ U = {v} := by
        rw [labels_tip,sdiff_eq_self_of_disjoint (by simp [h])]
      rw [ll,rr,BTree.root]
      exact ⟨by simp [Port.lawful],fun _ => .free (empty_subset _),fun _ => .free (empty_subset _),
        fun _ => .free (by simp)⟩
  | fork v i l j r a b =>
    obtain ⟨hi,hl,hj,hb⟩ := ht
    obtain ⟨ri,rs,rj,rt⟩ := route
    have eq : (labels i ∪ labels j) \ U = labels i \ U ∪ labels j \ U := by
      ext; simp only [mem_sdiff,mem_union]; tauto
    rw [labels_fork, union_inter_distrib_right,eq]
    exact ((a hi ri).edge rs hc hl).join ((b hj rj).edge rt hc hb) hc
end Twig
end DD
