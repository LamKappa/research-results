/- C21 adaptation of RP/SF167/RecordSize.lean, SHA-256 228ba621bd97ee9f1bb2dda348508d07ec0d44fe75f765df46bf0ef921036fbf. -/
import RP.SF165.Sale.Truncated
namespace R65.Sale
open Finset
open scoped Classical
noncomputable section
variable {T X : Type} [DecidableEq T] {d : Desk T} {b : Server T X} {s t : T → ℚ}


open Tempo Joint
variable {c : Chart} {m : Scale} {n N : ℕ}
def chartFor (c : Chart) (m : Scale) (d : Desk T) :=
  c.accepts m d.step ∧ c.accepts m (d.step*tick) ∧ c.accepts m ceiling
def power (n : ℕ) := ceilingSteps*n+1
def within (c : Chart) (m : Scale) (d : Desk T) (n : ℕ) (v : Panel d) :=
  ∀ i,c.covers m (power n) (v i)
def recorded (c : Chart) (m : Scale) (d : Desk T) (b : Server T X) (n : ℕ) (z : Log d X) :=
  z.1≤n ∧ within c m d n z.2.1 ∧ z.2.2.length≤n ∧
  ∀ w ∈ z.2.2, ∃ v,within c m d n v ∧ consult d b v=some w

omit [DecidableEq T] in
theorem increment (hc : chartFor c m d) (u : ℚ) :
    c.covers m ceilingSteps (d.step*truncate (clip u)) := by
  obtain ⟨k,hk,he,_⟩ := truncated65 u
  rw [←he,mul_left_comm]
  intro hm
  obtain ⟨hg,hh⟩ := hc.2.1 hm
  refine ⟨hg.nat_mul k,?_⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (Nat.cast_le.mpr hk) hh (abs_nonneg _) (Nat.cast_nonneg _)

theorem recorded.more {z : Log d X} (hz : recorded c m d b n z) (hn : n≤N) :
    recorded c m d b N z := by
  have hu : power n≤power N := Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) 1
  refine ⟨hz.1.trans hn,fun i => (hz.2.1 i).more hu,hz.2.2.1.trans hn,?_⟩
  intro w hw
  obtain ⟨v,hv,he⟩ := hz.2.2.2 _ hw
  exact ⟨v,fun i => (hv i).more hu,he⟩

theorem next_power (n) : power (n+1)=power n+ceilingSteps := by
  rw [power,power,Nat.mul_succ];omega

theorem recorded.update {z : Log d X} (hz : recorded c m d b n z) (hc : chartFor c m d) :
    recorded c m d b (n+1) (change d b z) := by
  have he := hz.more (Nat.le_succ _)
  have hk : 1≤ceilingSteps := enoughSteps
  rw [change]
  split
  · cases hv : consult d b z.2.1 with
    | none =>
      refine ⟨Nat.succ_le_succ hz.1,fun i => ?_,he.2.2⟩
      rw [next_power]
      exact (hc.2.2.one.more (le_trans hk (Nat.le_add_left _ _))).min
        ((hz.2.1 i).add (increment hc _))
    | some w =>
      refine ⟨he.1,fun i => ?_,Nat.succ_le_succ hz.2.2.1,?_⟩
      · dsimp only [purchase]
        split
        · rw [next_power]
          exact (hz.2.1 i).sub (hc.1.one.more hk)
        exact he.2.1 i
      intro w' hw
      rcases List.mem_cons.mp hw with h|h
      · subst w'
        exact ⟨_,he.2.1,hv⟩
      exact he.2.2.2 _ h
  exact he

theorem controlled (b : Server T X) (hc : chartFor c m d) (n : ℕ) :
    recorded c m d b n ((change d b)^[n] (first d X)) := by
  induction n with
  | zero => exact ⟨le_rfl,fun _ => Chart.covers.zero _ _ _,le_rfl,fun _ h => nomatch h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.update hc

end
end R65.Sale
