import Candidate.Dispatch.Erase

/-! Realize every record policy with actual dispatch dates. A waiting
policy leaves each bin at its earliest deadline. This need not recover
another policy's original *early* dates, only its assignment history. -/
noncomputable section
namespace OBP.Dispatch
open Multiset

open Classical in
def deadline (b : Bin) : ℝ :=
  if h : b ≠ 0 then (Classical.choose (FF.earliest b h)).d else 0

theorem deadline_spec {b : Bin} (h : b ≠ 0) :
    (∃ x ∈ b, deadline b = x.d) ∧ (∀ y ∈ b, deadline b ≤ y.d) := by
  classical
  rw [deadline,dite_eq_left h]
  obtain ⟨hh,hm⟩ := Classical.choose_spec (FF.earliest b h)
  exact ⟨⟨_,hh,rfl⟩,hm⟩

def dated (b : Bin) : Trip := ⟨b,deadline b⟩
def wait (l : List Bin) : Schedule := l.reverse.map dated

theorem wait_records (l : List Bin) : records (wait l) = l := by
  simp [records,loads,wait,List.map_map,Function.comp_def,dated]

theorem dated_safe {b : Bin} (h : b ≠ 0) (f : Fits b) : Safe (dated b) := by
  obtain ⟨hv,t,ht⟩ := f
  obtain ⟨⟨z,hz,e⟩,low⟩ := deadline_spec h
  exact ⟨hv,fun y hy => ⟨(ht y hy).1.trans ((ht z hz).2.trans e.ge),low y hy⟩⟩

variable {η : ℝ} {xs : List Item} {x : Item} {p q : List Bin} {t : ℝ}

theorem Persists.prefix {s r : Schedule} (h : Persists t s r) (a : Schedule) :
    Persists t (a ++ s) (a ++ r) := by
  induction a with
  | nil => exact h
  | cons b a ih => exact .keep le_rfl (fun _ => rfl) ih

theorem Persists.same (t : ℝ) (s : Schedule) : Persists t s s := by
  simpa using (Persists.more (t:=t) [] (by simp)).prefix s

theorem wait_persists (st : Step x p q) (hd : x.a ≤ x.d)
    (ne : ∀ b ∈ p, b ≠ 0) : Persists x.a (wait p) (wait q) := by
  cases st with
  | fresh =>
    have after : x.a ≤ (dated {x}).time := by
      obtain ⟨z,hz,he⟩ := (deadline_spec (show ({x} : Bin) ≠ 0 by simp)).1
      obtain rfl := mem_singleton.mp hz
      exact hd.trans he.ge
    have grow : Persists x.a [] [dated {x}] :=
      .more _ (List.forall_mem_cons.mpr ⟨after,by simp⟩)
    simpa [wait] using grow.prefix (wait p)
  | reuse a b c h =>
    have active : x.a ≤ deadline b := by
      obtain ⟨z,hz,he⟩ := (deadline_spec (ne b (by simp))).1
      exact (h.2 z hz).trans he.ge
    have next : x.a ≤ deadline (x ::ₘ b) := by
      obtain ⟨z,hz,he⟩ := (deadline_spec (show x ::ₘ b ≠ 0 by simp)).1
      rw [he]
      rcases mem_cons.mp hz with rfl|hz
      · exact hd
      exact h.2 z hz
    have step : Persists x.a (dated b :: wait a) (dated (x ::ₘ b) :: wait a) :=
      .keep (le_cons_self _ _) (fun early =>
        (early.elim (not_lt_of_ge active) (not_lt_of_ge next)).elim) (.same _ _)
    simpa [wait] using step.prefix (wait c)

namespace Realize
variable (P : Param.Policy η)

theorem good (h : Param.Input η xs) :
    ∀ b ∈ P.run xs, b ≠ 0 ∧ Fits b := by
  rw [← P.agree h]
  exact P.total.good h.1

theorem complete (h : Param.Input η xs) : Complete xs (wait (P.run xs)) := by
  constructor
  · have hcon : (P.run xs).sum = (xs : Bin) := by
      rw [← P.agree h]
      exact P.total.contents h.1
    simpa [records,cargo,List.sum_reverse] using
      (congrArg List.sum (wait_records (P.run xs))).trans hcon
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    have g := good P h a (List.mem_reverse.mp ha)
    exact ⟨g.1,dated_safe g.1 g.2⟩

def waiting : Rule η where
  plan xs _ := wait (P.run xs)
  valid _ h := complete P h
  causal x xs h := wait_persists (P.step x xs h) h.1.2.2.1
    (fun b hb => (good P (prior h) b hb).1)

theorem agrees : Agrees (waiting P) P := fun _ _ => wait_records _

theorem due (h : Param.Input η xs) : Due ((waiting P).plan xs h) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact (deadline_spec (good P h a (List.mem_reverse.mp ha)).1).1

end Realize

/-- Both directions use the same cap and preserve each bin, including
multiplicities, in order of first use up to the list reversal. -/
theorem representation (η : ℝ) :
    (∀ A : Rule η, ∃ P, Agrees A P) ∧
    (∀ P : Param.Policy η, ∃ A, Agrees A P ∧ ∀ xs h, Due (A.plan xs h)) :=
  ⟨fun A => ⟨_,A.erase_agrees⟩,
   fun P => ⟨_,Realize.agrees P,fun _ h => Realize.due P h⟩⟩

end OBP.Dispatch
