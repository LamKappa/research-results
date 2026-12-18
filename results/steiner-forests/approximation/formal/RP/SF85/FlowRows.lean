import RP.SF85.LinearRows
namespace R85.Matrix
noncomputable section
open Finset
open scoped Classical
variable {V E D X Y : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D]

open Form
variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
    (g : Net V E D) {P : Finset E} {z : Values E D} {es : List E} {n : ℕ}
    {a : Front E D} {M : Market E D} {f : D → E → ℚ} {x : E → ℚ}


def capacity (P : Finset E) (e : E) :=
  if Net.Band.Desk.can g P (g.ends e).1 (g.ends e).2 then (0:ℚ) else 1

def capacities (P : Finset E) : Rows (Id E D) :=
  each univ fun e =>
    [⟨constant 0,var (.edge e)⟩,⟨var (.edge e),constant (capacity g P e)⟩]

def guarded (d : D) : Rows (Id E D) := each univ fun e =>
  [⟨times (-1) (var (.edge e)),var (.flow d e)⟩,⟨var (.flow d e),var (.edge e)⟩]

def mark (P : Finset E) (v : V) := Net.tag (univ.filter fun w => Net.Band.Desk.can g P w v)

def conservation (P : Finset E) (d : D) : Rows (Id E D) :=
  each univ fun v =>
    let l := mark g P v
    let b := constant (g.required l d)
    let lhs := Form.sum univ (Id.flow d) (g.delta l)
    [⟨b,lhs⟩,⟨lhs,b⟩]

def supports (P : Finset E) :=
  capacities g P ++ each univ (fun d => guarded (E:=E) d ++ conservation g P d)

def edges (z : Values E D) (e : E) := z (.edge e)
def flows (z : Values E D) (d : D) (e : E) := z (.flow d e)

structure Valid (P : Finset E) (x : E → ℚ) (f : D → E → ℚ) : Prop where
  bounded : ∀ e, 0 ≤ x e ∧ x e ≤ 1
  zero : ∀ e, g.walk P (g.ends e).1 (g.ends e).2 → x e=0
  feasible : ∀ d, (∀ i, -x i ≤ f d i ∧ f d i ≤ x i) ∧ g.balance P d (f d)

omit [Fintype D] in
omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem valid_equiv : g.Supports P x ↔ ∃ f, Valid g P x f := by
  rw [g.finite_rows]
  constructor
  · rintro ⟨hx,hz,hh⟩
    choose f hf using hh
    exact ⟨f,hx,hz,hf⟩
  rintro ⟨f,hf⟩
  exact ⟨hf.bounded,hf.zero,fun d => ⟨f d,hf.feasible d⟩⟩

omit [Fintype D] in
omit [DecidableEq D] [QCode V] [QCode D] in
theorem cap_eq :
    holds (capacities g P) z ↔
    (∀ e, 0 ≤ edges z e ∧ edges z e ≤ 1) ∧
    ∀ e, g.walk P (g.ends e).1 (g.ends e).2 → edges z e=0 := by
  rw [capacities,every]
  simp [holds,capacity,Net.Band.Desk.can_test,edges]
  constructor
  · intro h
    constructor
    · intro i
      have hh := h i
      exact ⟨hh.1,hh.2.trans (by split <;> norm_num)⟩
    intro i hj
    have hh := h i
    rw [ite_eq_left hj] at hh
    exact le_antisymm hh.2 hh.1
  rintro ⟨h1,h2⟩ i
  refine ⟨(h1 i).1,?_⟩
  split
  next he => exact (h2 i he).le
  exact (h1 i).2

omit [Fintype D] [Fintype E] in
omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem mark_eq (P : Finset E) (v : V) : mark g P v = Net.tag (g.block P v) := by
  simp only [mark,Net.block,Net.Band.Desk.can_test]

omit [Fintype D] in
omit [DecidableEq D] [QCode D] in
theorem balance_eq (d : D) :
    holds (conservation g P d) z ↔ g.balance P d (flows z d) := by
  rw [conservation,every]
  simp [holds,mark_eq,Net.balance,flows,le_antisymm_iff]

omit [Fintype D] [DecidableEq E] in
omit [DecidableEq D] [QCode D] in
theorem guard_eq (d : D) :
    holds (guarded d) z ↔
      ∀ i, -edges z i ≤ flows z d i ∧ flows z d i ≤ edges z i := by
  rw [guarded,every]
  simp [holds,edges,flows]

omit [DecidableEq D] in
theorem supports_eq :
    holds (supports g P) z ↔ Valid g P (edges z) (flows z) := by
  rw [supports,both,every,cap_eq]
  simp only [mem_univ,true_implies,both,guard_eq,balance_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.bounded,h.zero⟩,h.feasible⟩⟩
end
end R85.Matrix

