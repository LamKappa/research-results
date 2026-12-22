import RP.SF167.Lattice
import RP.SF167.RowAmounts

/-! Every event and public duration is on a single dyadic grid. This is
uniform over every choice of previously purchased IDs, including the LP tree. -/
namespace R67
open Finset

def TickGrid {E : Type} (d : ℕ) : History E → Prop
  | .done => True
  | .tick _ t h => OnGrid d t ∧ TickGrid d h

namespace Net
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (g : Net V E D) {d : ℕ} {w : E → ℚ}

theorem loads (P : Finset E) (i : E) :
    g.load P i = 0 ∨ g.load P i = 1 ∨ g.load P i = 2 := by
  let S := (g.active P).filter (fun s => g.jump (tag s) i ≠ 0)
  have he : g.load P i = (S.card:ℚ) := by
    rw [show (S.card:ℚ)=∑ _i ∈ S, (1:ℚ) by simp]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro U _
    unfold cap
    split <;> simp_all
  have hs : S.card ≤ 2 := by exact_mod_cast he ▸ g.load_two P i
  rw [he]
  rcases (show S.card=0 ∨ S.card=1 ∨ S.card=2 by omega) with h|h|h <;> simp [h]

theorem grid_time (P : Finset E) (hw : ∀ i, OnGrid d (w i)) (e : E) :
    OnGrid (d*2) (g.timeTo P w e) := by
  unfold timeTo
  rcases g.loads P e with h|h|h
  · rw [h,div_zero]
    exact OnGrid.zero _
  · rw [h,div_one]
    exact (hw _).lift (Nat.dvd_mul_right ..)
  rw [h]
  simpa using (hw e).divide 2

theorem grid_update (P : Finset E) (hw : ∀ i, OnGrid d (w i)) (e i : E) :
    OnGrid (d*2) (g.updated P w (g.timeTo P w e) i) := by
  apply ((hw i).lift (Nat.dvd_mul_right ..)).sub
  rcases g.loads P i with h|h|h
  · rw [h,mul_zero];exact OnGrid.zero _
  · rw [h,mul_one];exact g.grid_time P hw e
  rw [h]
  simpa using (g.grid_time P hw e).mul_nat 2

theorem grid_growth (es : List E) (P : Finset E) (n : ℕ) (hw : ∀ i, OnGrid d (w i)) :
    TickGrid (d*2^n) (g.growth es n P w) := by
  induction n generalizing P w d with
  | zero => trivial
  | succ n ih =>
    rw [growth]
    split
    · trivial
    cases g.chooseEdge es P w with
    | none => trivial
    | some e =>
      rw [pow_succ',← Nat.mul_assoc]
      exact ⟨(g.grid_time P hw e).lift (Nat.dvd_mul_right ..),ih _ (g.grid_update P hw _)⟩

theorem grid_volume {h : History E} (hh : TickGrid d h) (P : Finset E) :
    OnGrid d (g.volume h P) := by
  induction h generalizing P with
  | done => exact OnGrid.zero _
  | tick i t h ih => exact (hh.1.mul_nat _).add (ih hh.2 _)

theorem grid_entries {h : History E} (hh : TickGrid d h) (P : Finset E)
    {s : ℚ} (hs : OnGrid d s) :
    ∀ t ∈ g.records h P s, OnGrid d t.start ∧ OnGrid d t.len := by
  induction h generalizing P s with
  | done => simp [records]
  | tick i t h ih =>
    rw [records]
    intro x hx
    rcases List.mem_append.mp hx with ha|ha
    · unfold batch at ha
      split at ha
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        exact ⟨hs,hh.1⟩
      contradiction
    exact ih hh.2 _ (hs.add hh.1) x ha

variable [Fintype D]

theorem grid_time_of {h : History E} (hh : TickGrid d h) (P : Finset E) (σ : Mask D) :
    OnGrid d (g.publicTime P h σ) := by
  unfold publicTime exposure
  apply OnGrid.sum
  exact fun i _ => (g.grid_entries hh P (OnGrid.zero d) _ (List.get_mem _ i)).2

end Net
end R67
