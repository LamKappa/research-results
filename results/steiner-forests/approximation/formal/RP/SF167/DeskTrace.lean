import RP.SF167.DeskMemory
import RP.SF167.Prepend
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open ForestDP
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {m₀ u₀ : V → V → ℚ}


inductive Flight (g : Net V E D) (N : Finset E) (m : V → V → ℚ) :
    V → V → Note V ℚ → Prop
  | stay (x : V) : Flight g N m x x ⟨[],0⟩
  | go {x y z : V} {h : Note V ℚ} (hw : g.walk N x y)
      (tail : Flight g N m y z h) : Flight g N m x z (Note.front m x y h)

variable {j₀ : Note V ℚ}

omit [Fintype V] [DecidableEq V] in
theorem Flight.sound (h : Flight g N m₀ x y j₀) : Trip g N m₀ x y j₀.fee := by
  induction h with
  | stay => exact .stay _
  | go h _ ih => exact (Trip.go h).thenGo ih

omit [Fintype V] in
theorem Flight.origin (m₀ : V → V → ℚ) (hw : g.walk N x y) :
    Flight g N m₀ x y (Note.seed m₀ x y) ∧ (Note.seed m₀ x y).trace.length ≤ 1 := by
  by_cases hh : x=y
  · subst y;rw [Note.seed,ite_eq_left rfl];exact ⟨.stay _,Nat.zero_le _⟩
  have he := Flight.go (m:=m₀) hw (Flight.stay y)
  rw [Note.seed,ite_eq_right hh]
  exact ⟨by simpa [Note.front] using he,le_rfl⟩

theorem flight_info (m₀ : V → V → ℚ) (hw : g.walk N x y) (n : ℕ) :
    let j := shortestAt g N m₀ n x y
    Flight g N m₀ x y j ∧ j.trace.length ≤ n+1 := by
  induction n generalizing x with
  | zero => rw [baseStep];exact Flight.origin _ hw
  | succ n ih =>
    rw [mainStep]
    dsimp only [Note.relaxStep]
    rcases (minimum Note.fee
      (((@Finset.serial V g.data.codeV univ).filter (can g N x)).map fun v =>
        Note.front m₀ x v (shortestAt g N m₀ n v y)) (Note.seed m₀ x y)).1 with he|he
    · rw [he]
      exact ⟨(Flight.origin _ hw).1,(Flight.origin _ hw).2.trans (by omega)⟩
    obtain ⟨v,hv,he⟩ := List.mem_map.mp he
    have h1 := (can_test _ _ _ _).mp (List.mem_filter.mp hv).2
    obtain ⟨h2,h3⟩ := ih (g.walk_trans (g.walk_symm h1) hw)
    rw [← he]
    exact ⟨.go h1 h2,Nat.succ_le_succ h3⟩

omit [DecidableEq E] in
theorem cheapest_stay (g : Net V E D) (N : Finset E) (m₀ : V → V → ℚ) (x : V) (n : ℕ) :
    (shortestAt g N m₀ n x x).fee ≤ 0 := by
  have h : (Note.seed m₀ x x).fee=0 := by simp [Note.seed]
  cases n with
  | zero => rw [baseStep];exact h.le
  | succ n =>
    rw [mainStep,Note.relaxStep]
    exact (minimum _ _ _).2.1.trans h.le

theorem cheapest_leg (m₀ : V → V → ℚ) (hw : g.walk N x v) (y : V) (n : ℕ) :
    (shortestAt g N m₀ (n+1) x y).fee ≤ m₀ x v + (shortestAt g N m₀ n v y).fee := by
  rw [mainStep,Note.relaxStep]
  exact (minimum _ _ _).2.2 _ (List.mem_map.mpr ⟨v,
    List.mem_filter.mpr ⟨by simp,(can_test _ _ _ _).mpr hw⟩,rfl⟩)

theorem compared (h : Simple g N m₀ x y S c) (hn : S.card ≤ n) :
    (shortestAt g N m₀ n x y).fee ≤ c := by
  induction h generalizing n with
  | stay => exact cheapest_stay _ _ _ _ _
  | leg hw hn' _ ih =>
    rw [card_insert_of_notMem hn'] at hn
    cases n with
    | zero => omega
    | succ n =>
      exact (cheapest_leg m₀ hw _ n).trans (add_le_add le_rfl (ih (Nat.le_of_succ_le_succ hn)))

def tripNote (g : Net V E D) (N : Finset E) (m : V → V → ℚ) :=
  shortestAt g N m (Fintype.card V)

theorem flight_min (hn : ∀ x y, g.walk N x y → 0 ≤ m₀ x y)
    (hw : g.walk N x y) :
    let j := tripNote g N m₀ x y
    Flight g N m₀ x y j ∧ j.trace.length ≤ Fintype.card V + 1 ∧
      j.fee = floydCost g N m₀ x y := by
  have hr := floyd_all hn
  obtain ⟨S,a,hle,h⟩ := (hr.real x y hw).prepend hn (Simple.stay y)
  obtain ⟨hf,hb⟩ := flight_info m₀ hw (Fintype.card V)
  rw [add_zero] at hle
  exact ⟨hf,hb,le_antisymm ((compared h (card_le_univ S)).trans hle) (shortest hr hf.sound)⟩
end Desk
end
end R67.Net.Band
