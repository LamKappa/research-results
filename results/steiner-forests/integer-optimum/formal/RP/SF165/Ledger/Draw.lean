import RP.SF165.Ledger.Sheet
import RP.SF165.Supply.Ordinary

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

open Supply.Grades (indexAt cutoffAt)
variable [Fintype E] [QCode D] [QCode E] [QCode V] {j₀ : ℕ}
    {hp : (g.labels P h).Nonempty} {A : Rate.Atlas}

omit [Fintype E] [DecidableEq D] [QCode D] [QCode E] [QCode V] in
theorem within_grade (ht : Graded (indexAt j₀)) (hj : j₀ < Supply.Grades.visits) :
    25 * Season.threshold Season.rounds ≤ Supply.Grades.seats ∧
    Season.threshold Season.rounds ≤ Supply.Grades.mStar := by
  have he : Season.threshold Season.rounds = cutoffAt (indexAt j₀) := by
    unfold Season.threshold Season.rounds
    rw [show Season.baseRank = _ from ht]
    rfl
  rw [he]
  exact ⟨(Supply.Grades.seats_bound hj).le,Supply.Grades.maximum_bound _ hj⟩

def draw (a : Shared g P F h Y T) (d : D) (hp : (g.labels P h).Nonempty)
    (hs : Supply.Stated g P h s₀)
    (hr : Supply.Rejected g P h d s₀ (desk g P h hp).tol)
    (x : (Supply.spread a.view.history d).Idx)
    (ht : Graded (indexAt x.1.val)) :
    Sheet a.view (Supply.contents a.view.history d x) s₀ (desk g P h hp).tol := by
  have hv := within_grade ht x.1.isLt
  have he := Supply.actual_list a.view.history x.1.isLt d
    ((Supply.sheets g P h (indexAt x.1.val)).get_mem x.2)
  refine ⟨_,ht,⟨a.cut,a.fixed⟩,hv.1,hv.2,?_,Supply.Pins.books a.view.history hs d x,
    (desk ..).tol_pos.le,?_,hr.1,fun k => hr.slot a.view.history x k⟩
  · exact ⟨he.1,lt_of_lt_of_le (by decide : 0<2) (Supply.Grades.index_low _),he.2.2.1,
      fun _ hi => (he.2.2.2 _ hi).trans (Nat.le_succ _)⟩
  · let u := desk g P h hp
    calc
      _ = Cfg.ε*u.Y := mul_div_cancel₀ _ u.size_pos.ne'
      _ = _ := congrArg (Cfg.ε*·) (desk_total a.view.history _)

theorem registered (B : Sheet a L s₀ τ) (N : Registers a) :
    Supply.Pins.Ordinary a s₀ L N.names := by
  refine ⟨B.books,fun J => N.owner J,N.bound,?_⟩
  intro J
  exact (N.bound J).trans ((Nat.mul_le_mul_left _ (a.high J)).trans B.space)

theorem schedule (B : Sheet a L s₀ τ) (hf : Rails.Last g P F T p) :
    Nonempty (Rails.Schedule a p Supply.Grades.seats) :=
  Rails.build a hf ((Nat.le_mul_of_pos_left _ (by decide : 0<25)).trans B.space)

end
end R65.Ledger
