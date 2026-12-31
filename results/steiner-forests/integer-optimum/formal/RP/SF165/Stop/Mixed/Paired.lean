import RP.SF165.Stop.Mixed.Raw
import RP.SF165.Stop.Mixed.Anchored

/-! The same two-person payment test gives a common upper bound on
the longest single period. It is checked at the actual participant's
plan, keeping that plan's signed correction and exposure together. -/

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


def quoted (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (o : Occ V E) :=
  Rate.paired (s₀ (letter g o)) (Pricing.fraction g P h (letter g o)) (fat g F o) (z (letter g o)).toBody - (z (letter g o)).K + Cfg.σ + (profile g P F h T o).free*Cfg.d

def room (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (o : Occ V E) :=
  quoted g P F h T s₀ z o -
    ((profile g P F h T o).kept * (profile g P F h T o).per (fat g F o) (z (letter g o)).sendB +
      (profile g P F h T o).broad * Rate.bonusMax +
      (profile g P F h T o).promise - Cfg.b*(s₀ (letter g o)) - (if (profile g P F h T o).forced (Pricing.priority g P h (letter g o)) then Cfg.b3*s₀ (letter g o) else 0))

omit tune in
theorem default_ok : Rate.Permits .ordinary Rate.idle :=
  .atom (Rate.idle_ok _)

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem quotes (ho : o ∈ book g T) (hc : nc g P F o = 2)
    {k l : Rate.Role} {A B : Rate.Plan} (ha : Rate.Permits k A) (hb : Rate.Permits l B) :
    let X := Rate.peakR (s₀ (letter g o)) (Pricing.priority g P h (letter g o)) (fat g F o) (profile g P F h T o).half A
    let Y := Rate.peakS (s₀ (letter g o)) (fat g F o) B
    let c := room g P F h T s₀ z o
    let p := profile g P F h T o
    0 ≤ c ∧ (p.kept ≠ 0 → X - (profile g P F h T o).per (fat g F o) (z (letter g o)).sendB ≤ c) ∧
      (p.broad ≠ 0 → Y - Rate.bonusMax ≤ c) ∧
      (p.free ≠ 0 → (s₀ (letter g o))*Cfg.d ≤ c) ∧ (profile g P F h T o).irreg (Pricing.priority g P h (letter g o)) (fat g F o) (z (letter g o)).sendB (s₀ (letter g o)) (Pricing.fraction g P h (letter g o)) ≤ quoted g P F h T s₀ z o := by
  intro X Y c p
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have hu := (R.terms.money _ hi).known_pair (fat g F o) (counts_valid a ho hc).1 ha hb
  dsimp only at hu
  rw [preferred] at hu
  have he :
      max (max 0 (if p.kept == 0 then 0 else X - (profile g P F h T o).per (fat g F o) (z (letter g o)).sendB))
        (max (if p.broad == 0 then 0 else Y - Rate.bonusMax)
          (if p.free == 0 then 0 else (s₀ (letter g o))*Cfg.d)) ≤ c := by
    have hh : (profile g P F h T o).reg (Pricing.priority g P h (letter g o)) (fat g F o) (z (letter g o)).sendB (s₀ (letter g o)) X Y ≤ quoted g P F h T s₀ z o := hu.1
    dsimp only [c,room,p]
    unfold Rate.Pair.reg at hh
    dsimp only at hh
    linarith only [hh]
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp he
  obtain ⟨h₀,h₂⟩ := max_le_iff.mp h₀
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  refine ⟨h₀,?_,?_,?_,hu.2⟩
  · intro h
    simpa only [beq_iff_eq,ite_eq_right h] using h₂
  · intro h
    simpa only [beq_iff_eq,ite_eq_right h] using h₃
  intro h
  simpa only [beq_iff_eq,ite_eq_right h] using h₄

theorem room_nn (ho : o ∈ book g T) (hc : nc g P F o = 2) :
    0 ≤ room g P F h T s₀ z o := (quotes R ho hc default_ok default_ok).1

theorem quote_pay {n : ℕ} (plan : Rails.Schedule a p n) (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : a.known (letter g o)) :
    quoted g P F h T s₀ z o - (profile g P F h T o).free*Cfg.d +
      (if a.normal o.1 o.2 then regular a z s₀ o else 0) + extra a s₀ plan o +
      receipts a z o + buffer a o + 9*Cfg.σ ≤ output a L s₀ z plan o := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  rw [output,ledger,pair_base hc,bill_known hm hk,quoted]
  have hx := coverage R plan ho hk
  unfold outside at hx
  linarith only [hx,leftover_nn a ho hm]

end
end R65.Stop.Mixed
