import RP.SF165.Ledger.Binding
import RP.SF165.Rate.Larger
import RP.SF167.MixedLedger

/-! Split the mixed rate once, over the actual occurrences of a
label. A two-owner priority row can move exactly vt into the pair
credit. All larger rows retain the entire ordinary share. -/

namespace R65.Stop.Mixed
noncomputable section
open Finset R67 R67.Era R67.Era.Season R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (mixed nc splitPart doublePart withinOwners waiting
  stranded realUse θ switchable)
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Crown V}
    {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
    {Q : Partition V}


def held (g : Net V E D) (P F : Finset E) (z : Mask D → Rate.Action) (i : Mask D) :=
  if (owners g P F i).card = 2 then (z i).vt else 0

def floor (g : Net V E D) (P F : Finset E) (h : History E) (z : Mask D → Rate.Action)
    (i : Mask D) (o : Occ V E) :=
  ((z i).v - held g P F z i)*splitPart g P F o +
    held g P F z i*(doublePart g F o - Pricing.fraction g P h i)

omit tune in
theorem preferred (g : Net V E D) (P : Finset E) (h : History E) (s₀ : Mask D → ℚ)
    (i : Mask D) :
    (kind g P h s₀ i).pr = Pricing.priority g P h i := by
  unfold kind Rate.classify
  split_ifs <;> simp_all [Rate.Kind.pr]

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem v_nn (hi : i ∈ g.labels P h) : 0 ≤ (z i).v :=
  (R.terms.money i hi).range.1.trans (R.terms.money i hi).range.2.1

theorem held_ok (hi : i ∈ g.labels P h) :
    0 ≤ held g P F z i ∧ held g P F z i ≤ (z i).v ∧
    (0 < held g P F z i → Pricing.priority g P h i = true) := by
  have hu := (R.terms.money _ hi).range
  unfold held
  split
  · refine ⟨hu.1,hu.2.1,fun ht => ?_⟩
    have he : kind g P h s₀ i = .priority := by
      by_contra hn
      exact ht.ne' (hu.2.2.2.2.1 hn)
    rw [← preferred g P h s₀,he]
    rfl
  exact ⟨le_rfl,v_nn R hi,fun h => (lt_irrefl _ h).elim⟩

theorem floor_budget (hi : i ∈ g.labels P h) (hm : mixed g P F i) :
    total (timesOf g T i) (floor g P F h z i) ≤ (z i).v*flatRate g P F T key i := by
  obtain ⟨h₁,h₂,h₃⟩ := held_ok R hi
  unfold floor
  rw [total.add,total.scale,total.scale]
  have hs := mul_le_mul_of_nonneg_left (Brief.split_floor key a hm) (sub_nonneg.mpr h₂)
  rcases h₁.eq_or_lt with he|he
  · rw [←he] at hs ⊢
    linarith only [hs]
  linarith only [hs,mul_le_mul_of_nonneg_left
    (Brief.double_floor key a hm hi R.latest (h₃ he)) h₁]

end
end R65.Stop.Mixed
