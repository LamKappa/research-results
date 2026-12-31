import RP.SF165.Ledger.Authorized
import RP.SF165.Ledger.FullBook
import RP.SF165.Ledger.Remainder
import RP.SF165.Stop.Mixed.Complete

/-! The mixed comparison and the three one-bit or multi-bit payments
are assembled on one common set of original edge IDs. A single grade
and a single table are processed in each use of 'grant'. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq D]
    [QCode V] [QCode E] [QCode D] [Nonempty V] [Nonempty D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {Z : Finset (TrialID V E)} {b : Finset V → Stop.Crown V} {key : Mask D → D}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ} {z : Mask D → Rate.Action}

theorem grant (M : Round a Z b key L s₀ τ z)
    (localPrice : ∀ (N : Registers a) (J : Finset V) (c : Card D),
      Rebate.Hold g P F h T J → Rebate.Fav g P F h T J →
      Model a (N.names J) L s₀ τ z J c → Instant a (N.names J) L s₀ z J c) :
    (∑ i ∈ g.labels P h,Role.trueDebit a L s₀ (returns a key) i (z i)) ≤ release a b L := by
  apply M.billing
  · exact fun _ hp plan => Stop.Mixed.complete M hp plan
  intro N J
  apply M.sole N J
  intro hj hp
  obtain ⟨c,W⟩ := stock M hj hp N
  exact ⟨_,full_book hj hp M N W (localPrice N J c hj hp W)⟩

end
end R65.Ledger
