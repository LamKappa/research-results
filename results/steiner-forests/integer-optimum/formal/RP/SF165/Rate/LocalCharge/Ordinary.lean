import RP.SF165.Rate.LocalCharge.Pay
import RP.SF165.Rate.LocalCharge.Quotes

/-! A true non-cap outside claimant gets the common A floor under
both B and E. Either companion case is fixed for its entire row. -/
namespace R65.Rate.LocalCharge
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (otherBasic realUse)
open R67.Guard (clip)
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {Y : ℚ} {T : Finset (Era V E)} {r : Era V E} {o o' o'' : Occ V E}
    {U U' U'' J : Finset V} {i j k : Mask D} {d : D}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}
    {z : Mask D → Rate.Action} {c : Ledger.Card D} {R : Finset D}
    {A : Finset (Finset V)}


omit tune in
theorem E_floor (P : Plan) (s : ℚ) (u : Bool) :
    A1 s u P ≤ E1 s u P ∧ A2 u P ≤ E2 u P := by
  unfold E1 E2
  split
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨le_max_left _ _,le_max_left _ _⟩

namespace Panel
variable (C : Panel a R L s₀ z J c)
include C

theorem basic (u : Entry a J i o) (ha : normalAsk a R L s₀ J c i) :
    Basic (stage a z J) (s₀ i) (earns g P h s₀ z i) (Era.weight g F o=1)
      (luck a R s₀ z J c o) (amount a R L s₀ z J c o) := by
  have hx := (C.funds.outer _ u.basic ha.2.2.1 _ u.atTime).1
  by_cases hb : routeB a R L s₀ J c i
  · rw [u.payB hb]
    refine ⟨hx,?_,?_⟩
    · intro he
      rw [ite_eq_left he]
      exact add_le_add (sub_le_sub (le_max_left _ _) le_rfl) le_rfl
    intro he
    rw [ite_eq_right he]
    exact add_le_add (sub_le_sub (le_max_left _ _) le_rfl) le_rfl
  rw [u.payE ha hb]
  refine ⟨hx,?_,?_⟩
  · intro he
    rw [ite_eq_left he]
    exact add_le_add (sub_le_sub (E_floor _ (s₀ i) _).1 le_rfl) le_rfl
  intro he
  rw [ite_eq_right he]
  exact add_le_add (sub_le_sub (E_floor _ (s₀ i) _).2 le_rfl) le_rfl

theorem normal_floor (u : Entry a J i o) (ha : normalAsk a R L s₀ J c i) :
    (stage a z J).half/2 ≤ amount a R L s₀ z J c o := by
  obtain ⟨_,hp⟩ := C.permits
  exact (C.basic u ha).floor hp (C.prices i u.basic)

theorem wall_money (u : Entry a J i o) (ht : a.edgeLabel i)
    (hn : ¬ c.inside (clip R i)) (hl : c.limit (clip R i)) (he : Era.weight g F o=1) :
    (stage a z J).z/2 ≤ luck a R s₀ z J c o := by
  have hr := ((C.active hn).2.nonneg (clip R i)).2.2
  exact (extra_wall C.bound (C.prices _ u.basic) hl (C.visible hn ht) hr).trans
    (C.funds.single _ u.basic hn _ u.atTime he)

theorem untrue_floor (u : Entry a J i o) (hb : openBill a R L J c i) :
    (stage a z J).half ≤ amount a R L s₀ z J c o := by
  have hx := (C.funds.outer _ u.basic hb.2.2.1 _ u.atTime).1
  rw [u.unrouted hb]
  split <;> linarith only [hx,C.bound.J,C.bound.lam]

theorem cap_floor (u : Entry a J i o)
    (hx : ¬ exceptions g P F h T L J i) (hn : ¬ c.inside (clip R i))
    (ht : a.edgeLabel i) (hc : kind g P h s₀ i = .capOrd) :
    (stage a z J).half ≤ amount a R L s₀ z J c o := by
  have h₀ := (C.funds.outer _ u.basic hn _ u.atTime).1
  rw [u.capped hx hn ht hc]
  split <;> linarith only [h₀,C.bound.L,C.bound.z,C.bound.rho]

end Panel

end
end R65.Rate.LocalCharge
