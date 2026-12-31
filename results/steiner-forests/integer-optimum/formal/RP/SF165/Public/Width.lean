import RP.SF165.Public.Size

namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}
variable {T : Finset (Era V E)} {r q : Era V E} {Y : ℚ}
    {Z L K : Finset (TrialID V E)} {a : TrialID V E} {W J : Finset V}

variable [Fintype D]
open Stop

def live (U : Finset V) (n : ℕ) (r : Era V E) : Prop := n ≤ heldAt r U
def hasU (b : Crown V) (r : Era V E) : Prop := b.u ∈ r.names
variable {b : Crown V}

namespace Scene
variable (c : Scene g P F h S p ρ Y T K)
include c

theorem shrink (hr : r ∈ T) (hq : q ∈ T) (hle : q.finish ≤ r.finish) :
    heldAt r U ≤ heldAt q U :=
  card_le_card (inter_subset_inter (c.earlier hr hq hle) (Subset.refl _))

theorem initial_live (U : Finset V) (n : ℕ) : Lower T (live U n) :=
  fun _ hr _ hq he hm => le_trans hm (c.shrink hr hq he)

theorem high (U : Finset V) : peak p U = height T (live U 1) := by
  rw [c.peak_height]
  exact same fun _ _ => card_pos.symm

theorem b_eq (hb : Hold S p (rank g ρ) U b) : b.b p U = height T (live U 2) := by
  rw [Crown.b,c.high]
  exact same fun _ hr => (c.top_live hr).trans ((c.next_live hr hb).symm)

theorem c_eq (hb : Hold S p (rank g ρ) U b) : b.c p U = height T (live U 3) := by
  rw [Crown.c,c.high]
  exact same fun _ hr => (c.top_live hr).trans ((c.third_live hr hb).symm)

theorem grant (b : Crown V) : p b.u = height T (hasU b) := c.total _

theorem gap (hb : Hold S p (rank g ρ) U b) :
    b.b p U - min (b.b p U) (p b.u) =
      height T (fun r => live U 2 r ∧ ¬hasU b r) := by
  have h₂ : Lower T (hasU b) := c.held b.u
  rw [c.b_eq hb,c.grant,height_diff (c.initial_live _ _) h₂]
  rcases le_total (height T (live U 2)) (height T (hasU b)) with he|he
  · rw [min_eq_left he,max_eq_left (sub_nonpos.mpr he),sub_self]
  · rw [min_eq_right he,max_eq_right (sub_nonneg.mpr he)]

theorem union_expiry (hb : Hold S p (rank g ρ) U b) :
    max (b.c p U) (p b.u) = height T (fun r => live U 3 r ∨ hasU b r) := by
  rw [c.c_eq hb,c.grant]
  have h₁ := c.initial_live U 3
  have h₂ : Lower T (hasU b) := c.held b.u
  rcases share h₁ h₂ with he|he
  · rw [max_eq_right (incl he)]
    exact same fun _ hr => ⟨Or.inr,fun h => h.elim (he _ hr) id⟩
  · rw [max_eq_left (incl he)]
    exact same fun _ hr => ⟨Or.inl,fun h => h.elim id (he _ hr)⟩

theorem just_two (hb : Hold S p (rank g ρ) U b) :
    max 0 (b.above p U) = height T (fun r => heldAt r U = 2 ∧ ¬hasU b r) := by
  have hu : Lower T (fun r => live U 3 r ∨ hasU b r) :=
    fun _ hr _ hq he h => h.imp (c.initial_live _ _ _ hr _ hq he) (c.held _ _ hr _ hq he)
  rw [Crown.above,c.b_eq hb,c.union_expiry hb,← height_diff (c.initial_live U 2) hu]
  apply same
  intro r _
  simp only [live,not_or]
  constructor
  · exact fun h => ⟨le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge h.2.1)) h.1,h.2.2⟩
  · exact fun h => ⟨h.1.ge,by rw [h.1]; decide,h.2⟩

end Scene
end
end R65.Public
