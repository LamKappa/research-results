module

public import OFT.Origins
public import OFT.Ties

/-! A second, explicit reading of the cuts in Lemmas 2 and 3. For
each level keep the actual right endpoint of the last high segment,
or the start of the current busy period. No history data reaches the
dispatcher. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

structure Last (ι : Type) where
  stop : State ι
  high : Option (State ι × ι)

structure Notes (ι : Type) where
  h : ι → ℤ
  l : ι → ℤ
  origin : ι → Finset ι
  last : ℤ → Last ι

variable {ι : Type} [Fintype ι] {I : Instance ι} {s v : State ι} {B : Run ι}
  {k lo : ℤ} {β : ℕ} {Λ u : ℝ} {i j y : ι} {q : Notes ι} {d : Last ι}

def Last.W (d : Last ι) (I : Instance ι) (s : State ι) :=
  ∑ i with I.r i < d.stop.t, (s.x i - d.stop.x i)

def Last.exceptions (d : Last ι) (I : Instance ι) (s : State ι) (h : ι → ℤ) (k : ℤ) :=
  (I.stack s).Q.filter fun i => h i < k ∧ I.r i < d.stop.t

def Last.witness (d : Last ι) (I : Instance ι) (k : ℤ) :=
  ∃ (e : State ι) (y : ι), d.high = some (e,y) ∧ I.Step e (some y) d.stop.t ∧
    d.stop = e.next (some y) d.stop.t ∧ k ≤ (I.stack e).c y ∧
    ∀ i ∈ I.live e, k ≤ (I.stack e).c i

def Notes.fresh (s : State ι) (lo : ℤ) (l : ι → ℤ) : Notes ι :=
  ⟨fun _ => lo,l,fun _ => ∅,fun _ => ⟨s,none⟩⟩

def Notes.update (q : Notes ι) (lo : ℤ) (I : Instance ι) (s : State ι) (y : ι) (u : ℝ) : Notes ι :=
  ⟨I.mark s lo q.h y,I.bump s q.l y,(I.stack s).stamp q.origin y,
    fun k => if k ≤ (I.stack s).c y then ⟨s.next (some y) u,some (s,y)⟩ else q.last k⟩

/-- Replaying a stack path with the literal records at its endpoints. -/
inductive Traced (I : Instance ι) (β : ℕ) (lo : ℤ) : State ι → Notes ι → Prop
  | init : Traced I β lo (State.initial ι) (.fresh (State.initial ι) lo (fun _ => lo))
  | idle {s : State ι} {q : Notes ι} {u : ℝ} (h : Traced I β lo s q) (e : I.Step s none u) :
      Traced I β lo (s.next none u) (.fresh (s.next none u) lo q.l)
  | busy {s : State ι} {q : Notes ι} {y : ι} {u : ℝ} (h : Traced I β lo s q)
      (e : I.Step s (some y) u) (m : (I.stack s).Move β y) :
      Traced I β lo (s.next (some y) u) (q.update lo I s y u)

theorem StackPath.traced (h : StackPath I β s) (lo : ℤ) : ∃ q, Traced I β lo s q := by
  induction h with
  | init => exact ⟨_,.init⟩
  | idle _ e ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨_,.idle h e⟩
  | run _ e m ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨_,.busy h e m⟩

structure Last.Correct (d : Last ι) (I : Instance ι) (s : State ι) (h l : ι → ℤ)
    (Λ : ℝ) (k : ℤ) : Prop where
  prior : d.stop.t ≤ s.t
  tag : ∀ i ∈ I.live s, k ≤ l i ↔ I.r i < d.stop.t
  upper : d.W I s ≤ Λ*dy k
  single : ∀ i, OldLow (I.stack s) l k i → d.W I s ≤ s.x i
  tight : ∀ j ∈ (I.stack s).Q, h j = k → d.witness I k ∧ d.W I s = 0

theorem Last.current (s : State ι) (e : Option (State ι × ι)) (I : Instance ι) :
    (Last.mk s e).W I s = 0 := by simp [Last.W]

theorem Last.rise (d : Last ι) (I : Instance ι) (s : State ι) (y : ι) (u : ℝ) :
    d.W I (s.next (some y) u) = d.W I s + (if I.r y < d.stop.t then u-s.t else 0) := by
  have he (i : ι) : (s.next (some y) u).x i - d.stop.x i =
      s.x i - d.stop.x i + inc (some y) (u-s.t) i := by rw [State.next];dsimp;ring
  simp only [Last.W,he,sum_add_distrib]
  have ht : ∑ i ∈ univ.filter (fun i => I.r i < d.stop.t), inc (some y) (u-s.t) i =
      if I.r y < d.stop.t then u-s.t else 0 := by
    by_cases hh : I.r y < d.stop.t
    · rw [sum_eq_single y,inc_same,ite_eq_left hh]
      · intro i _ hi;exact inc_miss (by simp [Ne.symm hi]) _
      · simp [hh]
    · rw [ite_eq_right hh]
      apply sum_eq_zero
      intro i hi
      have hn : i ≠ y := by rintro rfl;exact hh (mem_filter.mp hi).2
      exact inc_miss (by simp [Ne.symm hn]) _
  rw [ht]

theorem Last.Correct.fewer {h l : ι → ℤ} (e : d.Correct I s h l Λ k) :
    d.exceptions I s h k ⊆ missed (I.stack s) h l k := by
  intro i hi
  obtain ⟨hm,hh,hr⟩ := mem_filter.mp hi
  exact mem_missed.mpr (Or.inr ⟨(e.tag _ (Instance.mem_Q.mp hm).1).mpr hr,hm,hh⟩)

end OFT
