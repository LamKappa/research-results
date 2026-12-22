import RP.SF167.GridClock
namespace R67
open Finset

def rateDen : ℕ := (10^12)^3*2*2000000000002^2
def poolDen (d m : ℕ) := d * (211644244534375*rateDen) * m
def gridMax (V E : Type) [Fintype V] [Fintype E] := Net.letterBound V E + 1
def baseDen (d : ℕ) (E : Type) [Fintype E] := d*2^Fintype.card E

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D)
    {d : ℕ} {P : Finset E} {es : List E} {σ : Mask D}

namespace OnGrid
theorem to_pool {m : ℕ} {x : ℚ} (hx : OnGrid d x) : OnGrid (poolDen d m) x :=
  (hx.lift (Nat.dvd_mul_right ..)).lift (Nat.dvd_mul_right ..)

theorem of_unit {m d : ℕ} {x : ℚ} (h : OnGrid (rateDen*m) x) :
    OnGrid (poolDen d m) x :=
  h.lift (Nat.mul_dvd_mul_right ((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_left ..)) _)
end OnGrid

namespace Orders
def setSize (g : Net V E D) (es : List E) (P : Finset E) :=
  max 1 (g.labels P (g.ordinary es P)).card

def sheet (V E : Type) [Fintype V] [Fintype E] (d : ℕ) :=
  poolDen (baseDen d E) (gridMax V E)

def localGrid (es : List E) (d : ℕ) (P : Finset E) :=
  poolDen (baseDen d E) (setSize g es P)

omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem size_range (es : List E) (P : Finset E) :
    0 < setSize g es P ∧ setSize g es P ≤ gridMax V E :=
  ⟨lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..),max_le (Nat.succ_pos _)
    ((g.labels_bound P es).trans (Nat.le_succ _))⟩

omit [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem local_range (hd : 0 < d) (es : List E) (P : Finset E) :
    0 < localGrid g es d P ∧ localGrid g es d P ≤ sheet V E d := by
  have hh := (size_range g es P).1
  exact ⟨by unfold localGrid poolDen baseDen rateDen;positivity,
    Nat.mul_le_mul_left _ (size_range g es P).2⟩

theorem unit_grid (i : Fin (row g es P).count) :
    OnGrid (rateDen*setSize g es P) ((row g es P).mass i) := by
  revert i
  rw [row,Setup.market]
  by_cases ho : g.possible ∧ (∀ e, e ∈ es)
  · rw [dite_eq_left ho]
    unfold Net.book
    by_cases hp : (g.labels P (g.ordinary es P)).Nonempty
    · rw [dite_eq_left hp]
      intro i
      have he : setSize g es P=(g.labels P (g.ordinary es P)).card :=
        max_eq_right (card_pos.mpr hp)
      rw [he]
      change OnGrid _ (1/((rateDen*(g.labels P (g.ordinary es P)).card:ℕ):ℚ))
      simpa only [one_mul] using (OnGrid.one 1).divide (rateDen*(g.labels P (g.ordinary es P)).card)
    rw [dite_eq_right hp]
    exact fun i => Fin.elim0 i
  rw [dite_eq_right ho]
  exact fun i => Fin.elim0 i

theorem load_grid (P : Finset E) (σ : Mask D) :
    OnGrid (rateDen*setSize g es P) ((row g es P).v σ) := by
  unfold Market.v Bid.fraction
  apply OnGrid.sum
  intro i _
  split
  · exact unit_grid _ i
  exact OnGrid.zero _

theorem receipt_grid (P : Finset E) (es : List E) (hw : ∀ i, OnGrid d (g.cost i)) :
    OnGrid (localGrid g es d P) (Matrix.received g (row g es) P) := by
  have h₀ : OnGrid 211644244534375 p := ⟨113190483010542,by norm_num [p]⟩
  have hs (F : Finset E) : OnGrid (baseDen d E) (g.bill F) :=
    (OnGrid.sum F (fun i _ => hw i)).lift (Nat.dvd_mul_right ..)
  have h₁ : OnGrid (rateDen*setSize g es P*baseDen d E) ((row g es P).C g) :=
    OnGrid.sum _ (fun i _ => (unit_grid g i).mul (hs ((row g es P).bid i).buy))
  have he : localGrid g es d P=211644244534375*(rateDen*setSize g es P*baseDen d E) := by
    unfold localGrid poolDen;ring
  rw [he]
  exact h₀.mul h₁

end Orders
end R67
