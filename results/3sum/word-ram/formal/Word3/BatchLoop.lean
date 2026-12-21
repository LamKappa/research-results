import Word3.BatchPass

/-! Groups own disjoint exposed cells. No firing queue needs to be
kept between two passes. The live summary is the output matrix itself. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {Q : X → Task T w} {u : (x : X) → (Q x).Chunk}
variable {B : X → ℕ} {U : Panel.Engine T} {x : X} {D : Device} {s y z : Store}
variable {O : X → ℕ} {r : (x : X) → (Q x).Request}

namespace Task
variable (q : Task T w)

def group (i : Fin q.batches) : q.Chunk := q.enumeration.symm i
theorem group_id (i : Fin q.batches) : q.gid (q.group i) = i.val :=
  congrArg Fin.val (q.enumeration.apply_symm_apply i)

def base (o : ℕ) := o+q.cells
def stop (U : Panel.Engine T) (o : ℕ) := q.base o+q.space U

def stored (o i : ℕ) (m : Store) :=
  ∀ a : q.Chunk, i ≤ q.gid a → q.landed a o 0 m

theorem store_visible {o i : ℕ} (h : q.stored o i y)
    (e : ∀ j, o ≤ j → j < q.base o → z j = y j) :
    q.stored o i z := by
  intro a ha j hj g
  exact (e _ (Nat.le_add_right ..) (Nat.add_lt_add_left (q.cell_bound_at a j) o)).trans
    (h a ha j hj g)

theorem maint {o : ℕ} {i : Fin q.batches} (h : q.stored o (i.val+1) y) (r : q.Request) :
    q.stored o (i.val+1) (q.put (q.group i) r o y) := by
  intro v hv a ha hit
  apply Eq.trans _ (h v hv a ha hit)
  apply q.put_keep
  intro e eq
  have he := q.single _ _ hit e (Nat.add_left_cancel eq)
  rw [he,q.group_id] at hv
  omega

theorem progress {o : ℕ} {i : Fin q.batches} (h : q.stored o (i.val+1) y)
    (g : q.landed (q.group i) o 0 y) : q.stored o i.val y := by
  intro v hv
  by_cases e : q.gid v = i.val
  · have e' : v = q.group i := q.enumeration.injective (Fin.ext (e.trans (q.group_id i).symm))
    exact e'.symm ▸ g
  · exact h _ (by omega)

theorem assigned {o : ℕ} (h : q.stored o 0 y) {c : ℤ} (hc : c ∈ q.data.target)
    (g : q.A) (f : q.U) : y (o+q.location c g f) = q.result (c,g,f) := by
  obtain ⟨i,rfl⟩ := q.represented hc
  let v := q.owner (q.c i.val) g f
  let r : q.Request := (i,f)
  have e : q.hit v r := (q.group_eq v r).mpr rfl
  exact (h v (Nat.zero_le _) r (Nat.zero_le _) e).trans (q.payload_eq v r e)

end Task

structure Board (C : Context X) (Q : X → Task T w) (U : Panel.Engine T) (O : X → ℕ) :
    Prop extends Interface C Q where
  first : 9 ≤ C.first
  site : NatFast C O
  positive : ∀ x, 9 ≤ O x
  roomAt : ∀ {x D m}, C.ready x D m →
    C.first+2 ≤ C.fence x ∧ C.fence x ≤ O x ∧ (Q x).stop U (O x) ≤ D.words
  stable : ∀ {x D s y}, C.ready x D s →
    (∀ i ≥ 9, i < O x ∨ (Q x).stop U (O x) ≤ i → y i = s i) → C.ready x D y

namespace Board
structure Step (C : Context X) (Q : X → Task T w) (U : Panel.Engine T) (O : X → ℕ)
    (x : X) (D : Device) (m : Store) (i : ℕ) (y : Store) : Prop where
  data : C.ready x D y
  frame : Outside C O (fun z => (Q z).stop U (O z)) x m y
  written : (Q x).stored (O x) i y

def process (b : Board C Q U O) : Tour C (fun x => (Q x).batches) where
  state := Step C Q U O
  change := by
    intro x D m i y z h k
    have l := (b.roomAt h.data).2.1
    exact ⟨C.stable h.data k,fun j lo e t => (k _ e).trans (h.frame j lo e t),
      (Q x).store_visible h.written (fun _ h _ => k _ (.inr (l.trans h)))⟩
  start := by
    intro x D m y h k
    refine ⟨C.stable h k,fun _ _ e _ => k _ e,?_⟩
    intro v hv
    exact (Nat.not_le.mpr ((Q x).enumeration v).isLt hv).elim

end Board
end Word3.DenseJob
