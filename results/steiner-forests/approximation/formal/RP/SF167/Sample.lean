import RP.SF167.CoinRead
import RP.SF167.Run
namespace R67.Solver
open Finset
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D)
    {P F : Finset E} {es : List E} {x : E → ℚ}

def seedLength (V E : Type) [Fintype V] [Fintype E] :=
  Fintype.card E * widthOf (need (Net.orderBound V E))

theorem budget : (lottery g).consumes (seedLength V E) := by
  unfold seedLength
  rw [← exact_width]
  by_cases hg : g.possible
  · rw [lottery,ite_eq_left hg]
    split
    · trivial
    rw [Orders.random,ite_eq_left hg,Program.totalRandom,Lottery.budget_image]
    exact Program.budget _ _ (Orders.size hg (Orders.listed E)) _ _
  rw [(reject g hg).2.1];trivial

noncomputable def sample (j : ℕ) := (lottery g).readWord j

theorem per_seed (hg : g.possible) (j : ℕ) :
    ∃ H, sample g j = some H ∧ g.serves H ∧ g.forest H :=
  Lottery.selected _ (lottery g) (random_path g hg).1 _

theorem impossible (hg : ¬g.possible) (j : ℕ) :
    sample g j = none ∧ ¬∃ H, g.serves H := by
  rw [sample,(reject g hg).2.1,Lottery.readWord]
  exact ⟨rfl,(reject g hg).2.2⟩

theorem sampling (hg : g.possible) :
    let k := seedLength V E
    (∑ j : Fin (2^k), g.bill ((sample g j.val).getD ∅)) ≤
      ((2^k:ℕ):ℚ) * ((33567/20000)*g.opt ∅) := by
  have h := Lottery.identity (fun f : Option (Finset E) => g.bill (f.getD ∅))
    (lottery g) _ (budget g)
  exact h.trans_le (mul_le_mul_of_nonneg_left (random_path g hg).2.1 (Nat.cast_nonneg _))

theorem zero (hg : g.possible) (hz : g.opt ∅=0) :
    solve g=some (direct g) ∧ (∀ j, sample g j=some (direct g)) ∧ g.bill (direct g)=0 := by
  obtain ⟨hp,hc⟩ := fast_zero g hg (Orders.listed E) hz
  change accepts g=true at hp
  rw [solve,ite_eq_left hg,ite_eq_left hp]
  refine ⟨rfl,fun j => ?_,hc⟩
  rw [sample,lottery,ite_eq_left hg,ite_eq_left hp,Lottery.readWord]

end R67.Solver
