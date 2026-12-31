import BOne.TicketData

/-! Subtract a whole subpopulation at every binary prefix before
ranking. The two counts are nonnegative sums over original positions. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Interval
open Word3 Word3.Ram BOne.Arrays Finset
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {N d M T : X → ℕ} {f g : (x : X) → Fin (N x) → ℕ}

variable {q y : X → ℕ}

abbrev eligible {n : ℕ} (f g : Fin n → ℕ) (q y : ℕ) (i : Fin n) :=
  f i=q ∧ g i ≠ y

theorem measure {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (k b : ℕ) :
    (mass P k b:ℤ) = ∑ i, if P i ∧ node k i = b then (1:ℤ) else 0 := by
  rw [←sum_filter,sum_const,mass,group,population,filter_filter]
  simp

theorem exclude {n d : ℕ} (f g : Fin n → ℕ) (h : n ≤ 2^d) (hg : ∀ i, g i < 2^d)
    (a x k b : ℕ) (hx : x < 2^d) (hk : k ≤ d) (hb : b < 2^d) :
    value d f (fun _ => 0) (address d a 0 k b) - value d f g (address d a x k b) =
      (mass (eligible f g a x) k b:ℤ) := by
  have z : 0 < 2^d := Nat.pow_pos (by decide : 0 < 2)
  rw [result h (fun _ => z) a 0 k b z hk hb,result h hg a x k b hx hk hb,
    measure,measure,measure,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases c : g i = x <;> simp [eligible,c]

structure Stored (C : Context X) (N d : X → ℕ)
    (f g : (x : X) → Fin (N x) → ℕ) : Prop where
  input : Data C N d f g
  common : Dict.Lookup C (fun x => value (d x) (f x) (fun _ => 0))
  narrow : Dict.Lookup C (fun x => value (d x) (f x) (g x))

theorem Stored.pull (l : Stored C N d f g) (e : Embeds E C π) :
    Stored E (N ∘ π) (d ∘ π) (fun i => f (π i)) (fun i => g (π i)) :=
  ⟨l.input.pull e,l.common.pull e,l.narrow.pull e⟩

theorem Stored.counts (l : Stored C N d f g) (a : NatFast C q) (b : NatFast C y)
    (hy : ∀ x, y x < 2^d x) :
    Counts C N d (fun x => eligible (f x) (g x) (q x) (y x)) := by
  have p := l.input
  refine ⟨p.count,p.width,p.size,?_⟩
  intro Y E π e k t u v h₁ h₂
  have w := p.width.pull e
  have z := l.common e (addr_fast w (e.nat a) (.const E 0) u v)
  have r := l.narrow e (addr_fast w (e.nat a) (e.nat b) u v)
  apply (z.sub r).change
  intro j
  have vt : t j < 2^d (π j) := by
    rcases h₂ j with i|i
    · exact i.trans_le (p.size _)
    · rw [i];exact Nat.pow_pos (by decide : 0 < 2)
  exact exclude (f (π j)) (g (π j)) (p.size _) (fun i => (p.range _ i).2)
    (q (π j)) (y (π j)) (k j) (t j) (hy _) (h₁ _) vt

end BOne.Interval
