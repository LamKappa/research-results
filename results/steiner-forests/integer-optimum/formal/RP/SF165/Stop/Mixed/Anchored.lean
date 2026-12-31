import RP.SF165.Stop.Mixed.Anchors

/-! Outage, ordinary-group credit, and the second request are on a
single occupation ledger. No second credit is assumed when the request
is absent. -/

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


def outside (a : Season.Scene g P F h Y T) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action)
    {p : Finset V → D} {n : ℕ} (plan : Rails.Schedule a p n) (o : Occ V E) :=
  anchor a plan.other s₀ (activeTime a z) (letter g o) + outage a plan (letter g o)

def extra (a : Season.Scene g P F h Y T) (s₀ : Mask D → ℚ) {p : Finset V → D}
    {n : ℕ} (_plan : Rails.Schedule a p n) (o : Occ V E) :=
  if mandatory g P F h T p o then Cfg.b3*s₀ (letter g o) else 0

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R

variable {n : ℕ} (plan : Rails.Schedule a p n)

theorem outside_nn (ho : o ∈ book g T) : 0 ≤ outside a s₀ z plan o :=
  add_nonneg (anchor_nn R (listed a.clock ho) plan.other) (outage_nn ..)

theorem extra_nn (ho : o ∈ book g T) : 0 ≤ extra a s₀ plan o := by
  unfold extra
  split
  · exact mul_nonneg (by decide +kernel) (R.prices _ (listed a.clock ho)).1
  exact le_rfl

theorem coverage (ho : o ∈ book g T) (hk : a.known (letter g o)) :
    (if a.normal o.1 o.2 then regular a z s₀ o else 0) + extra a s₀ plan o ≤
      outside a s₀ z plan o := by
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have hs := (R.prices _ hi).1
  have ho₁ :
      (if a.normal o.1 o.2 then regular a z s₀ o else 0) ≤
      if letter g o ∈ withinOwners a a.baseGroups then
        (1-Cfg.b3-largest g P F (activeTime a z) (letter g o))*s₀ (letter g o) else 0 := by
    split
    next hn =>
      have hw : letter g o ∈ withinOwners a a.baseGroups :=
        mem_filter.mpr ⟨hi,a.ordinary_group (at_book.mp ho).1 (at_book.mp ho).2 hn⟩
      rw [ite_eq_left hw,regular]
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub (by decide +kernel : Cfg.b ≤ 1-Cfg.b3) le_rfl) hs
    split
    · exact mul_nonneg (sub_nonneg.mpr ((ceiling R _).trans (by decide +kernel))) hs
    exact le_rfl
  have ho₂ :
      extra a s₀ plan o ≤ (if letter g o ∈ withinOwners a plan.other then
        Cfg.b3*s₀ (letter g o) else 0) + outage a plan (letter g o) := by
    unfold extra
    split
    next hm => exact alternate R plan ho hk hm
    refine add_nonneg ?_ (outage_nn ..)
    split
    · exact mul_nonneg (by decide +kernel) hs
    exact le_rfl
  unfold outside anchor
  have he : reroute a s₀ (letter g o) = 0 := ite_eq_right fun h => h.1 hk
  rw [he,mul_zero,add_zero,add_assoc]
  exact add_le_add ho₁ ho₂

theorem regular_fee (ho : o ∈ book g T) (hn : a.normal o.1 o.2) :
    (Cfg.b - Cfg.o) * (s₀ (letter g o)) ≤ outside a s₀ z plan o := by
  have hk := (a.ordinary_group (at_book.mp ho).1 (at_book.mp ho).2 hn).1
  have hh := coverage R plan ho hk
  rw [ite_eq_left hn,regular] at hh
  exact (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl (ceiling R _))
    (R.prices _ (listed a.clock ho)).1).trans
      ((le_add_of_nonneg_right (extra_nn R plan ho)).trans hh)

theorem relief (ho : o ∈ book g T) (hk : ¬a.known (letter g o))
    (hj : J ∈ owners g P F (letter g o)) (ht : timely g P F T a.cap J (letter g o)) :
    Rate.relief (kind g P h s₀ (letter g o)) (s₀ (letter g o)) (Pricing.fraction g P h (letter g o)) ≤
      outside a s₀ z plan o := by
  rw [Rate.relief,preferred]
  split
  next hp =>
    have he (Q : Partition V) : letter g o ∉ withinOwners a Q :=
      fun h => hk (mem_filter.mp h).2.1
    have hs : switchable a (letter g o) := ⟨hk,hp,J,hj,ht⟩
    rw [outside,anchor,ite_eq_right (he _),ite_eq_right (he _),zero_add,zero_add,
      reroute,ite_eq_left hs]
    exact le_add_of_nonneg_right (outage_nn ..)
  exact outside_nn R plan ho

end
end R65.Stop.Mixed
