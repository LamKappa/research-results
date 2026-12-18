import RP.Relay.Users
import RP.Relay.AllPrices
namespace Relay.Users
open Finset
variable {I D X : Type} [DecidableEq I] (u : Users I D)

def payment (s : I → ℚ) (i : I) :=
  answer (u.order.ideal s i) (u.width i) (u.toll s i)

def level (s : I → ℚ) (i : I) := (u.payment s i).v

def available (s : I → ℚ) (i : I) :=
  ValidReply (u.order.ideal s i) (u.width i) (u.toll s i) (u.payment s i)

theorem pricing (hu : u.Sound) {s : I → ℚ} (hs : pricesOK u.order s)
    {i : I} (hi : i ∈ u.order.keys) : u.available s i := by
  obtain ⟨h0,h1⟩ := u.order.ideal_ok hs i hi
  obtain ⟨hw,hv⟩ := width_spec hu hi
  obtain ⟨ha,hb⟩ := toll_bounds hu s hi
  exact certified h0 h1 hw hv ha hb

theorem prices_in (hu : u.Sound) {s : I → ℚ} (hs : pricesOK u.order s) :
    u.order.Weights (u.level s) :=
  fun _ hi => ⟨(u.pricing hu hs hi).bounds.1,(u.pricing hu hs hi).bounds.2.1⟩

theorem no_far (s : I → ℚ) (i : I) (hf : u.order.far i = true) : u.level s i=0 := by
  unfold level payment
  rw [Desk.ideal,ite_eq_left hf,answer,ite_eq_left rfl]
  rfl

abbrev Test (I X : Type) := (I → ℚ) → Option (Trade I X)

def update (t : Test I X) (s : I → ℚ) : Action I X :=
  match t s with
  | some r => .decrease r
  | none => .increase (u.order.setRate (u.level s))

def output (t : Test I X) := u.order.sales (u.update t)

structure Implements (t : Test I X) (w : I → ℚ) (B : ℚ) (allowed : Trade I X → Prop) :
    Prop where
  times : u.Sound
  cap : u.order.tight w
  sells : ∀ s, pricesOK u.order s → ∀ r, t s = some r →
    u.order.Used s r ∧ u.order.Remote r ∧ allowed r
  admits : ∀ s, pricesOK u.order s → t s = none →
    (∀ i ∈ u.order.keys, u.available s i) →
    u.order.Admitted s (u.level s) w B

variable {u} {t : Test I X} {w : I → ℚ} {B : ℚ} {allowed : Trade I X → Prop}
theorem appropriate (ht : u.Implements t w B allowed) :
    u.order.Correct (u.update t) w B allowed := by
  refine ⟨?_,ht.cap,?_⟩
  · intro s hs b hb
    unfold update at hb
    cases hx : t s with
    | none => rw [hx] at hb; cases hb
    | some r =>
      rw [hx] at hb
      cases hb
      exact ht.sells s hs _ hx
  · intro s hs v hv
    unfold update at hv
    cases hx : t s with
    | some b => rw [hx] at hv; cases hv
    | none =>
      rw [hx] at hv
      cases hv
      exact u.order.round_reply hs ht.cap (u.prices_in ht.times hs)
        (fun i _ => u.no_far s i) (ht.admits _ hs hx (fun _ hi => u.pricing ht.times hs hi))

/-- The public program is the same for all comparison objects.
`Implements` is the separation contract, not an input. -/
theorem accrued (ht : u.Implements t w B allowed) :
    let xs := u.output t
    let R := u.order.rounds
    (∀ b ∈ xs, allowed b) ∧ xs.length ≤ R*u.order.size ∧
    (∀ i ∈ u.order.keys, Desk.asked i xs ≤ R) ∧
    p*(totalCost xs/R) ≤ J*u.order.Y ∧
    p*(totalCost xs/R)-J*(totalRefund w xs/R) ≤ B+5*ε*u.order.Y := by
  have hh := appropriate ht
  exact ⟨(Desk.auction hh).1,(Desk.auction hh).2.1,
    (Desk.auction hh).2.2.1,Desk.normalized hh⟩

end Relay.Users

