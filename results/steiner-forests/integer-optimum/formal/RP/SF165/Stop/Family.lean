import RP.SF165.Stop.Ledger
import RP.SF165.Stop.Auction
import RP.SF165.Stop.BatchBound

/-! Every step recomputes a fresh unit-cover table from the current
public state. This family has the same arity for all input sizes. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}

namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

variable [QCode E] {k : ℕ} {c : ℚ}
open R65.Stop.Units

def seller (d : Domain V E D) (k t : ℕ) (s : State V E) :=
  (d.shop t s).auction d.net (d.menu s) k

def sales (d : Domain V E D) (k t : ℕ) (s : State V E) :=
  (d.seller k t s).batch

def next (d : Domain V E D) (k t : ℕ) (s : State V E) (j : Draw) :=
  d.applyBatch s (d.sales k t s j)

def affordable (d : Domain V E D) (s : State V E) (t : ℕ) (b : ℚ) :=
  (d.shop t s).affords d.net (d.menu s) (d.high s + b)

theorem offers (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k) (t : ℕ) :
    (d.seller k t s).Rules ((d.shop t s).Valid d.net (d.menu s))
      (mass d.p (d.shop t s).keys) :=
  Shop.legal (hd.shop_ok hs t) hk (Shop.default_upper _ _ (hd.shop_ok hs t))

theorem accepted (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k)
    (t : ℕ) (j : Draw) : d.Works s t (d.sales k t s j) :=
  fun _ hw => ((offers hd hs hk t).from_batch j hw).1

theorem next_ok (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k)
    (t : ℕ) (j : Draw) : d.Sound (d.next k t s j) :=
  kept hd hs (accepted hd hs hk t j)

theorem hits (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k)
    (t : ℕ) (hx : x ∈ (d.shop t s).keys) :
    measure.eval (fun j => mark (x ∈ seen (d.sales k t s j))) = Cfg.h :=
  (offers hd hs hk t).marginal hx

theorem unhit (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k)
    (t : ℕ) (x : V) :
    measure.eval (fun j => mark (x ∈ d.fresh (d.next k t s j))) =
      (1-Cfg.h)*mark (x ∈ d.fresh s) := by
  simp only [next,fresh_next,mem_sdiff]
  by_cases hx : x ∈ d.fresh s
  · simp only [hx,true_and,mark_yes,mul_one]
    exact avoid _ (hits hd hs hk t (mem_union_right _ hx))
  simp only [hx,false_and,mark_no,not_false_eq_true,Mean.const,mul_zero]

theorem joint (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k)
    (t : ℕ) (x y : V) :
    (1-Cfg.h)^2*mark (x ∈ d.fresh s ∧ y ∈ d.fresh s) ≤
      measure.eval (fun j => mark (x ∈ d.fresh (d.next k t s j) ∧ y ∈ d.fresh (d.next k t s j))) := by
  by_cases h : x ∈ d.fresh s ∧ y ∈ d.fresh s
  · rw [mark_yes h,mul_one]
    simp only [next,fresh_next,mem_sdiff,h.1,h.2,true_and]
    exact (offers hd hs hk t).joint (mem_union_right _ h.1) (mem_union_right _ h.2)
  rw [mark_no h,mul_zero]
  exact measure.lower fun _ => mark_nn _

theorem old_balance (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k)
    (t : ℕ) (p : V → ℚ) :
    measure.eval (fun j => ∑ v ∈ d.roots s \ seen (d.sales k t s j), p v) =
      (1-Cfg.h)*mass p (d.roots s) := by
  simp only [sdiff_eq_filter, sum_filter]
  rw [Mean.sum,mass,mul_sum]
  apply sum_congr rfl
  intro v hv
  have hu := avoid _ (hits hd hs hk t (x:=v) (mem_union_left _ hv))
  rw [← hu,← Mean.right]
  exact measure.congr fun j => by
    by_cases he : v ∈ seen (d.sales k t s j) <;> simp [mark,he]

end Domain

end
end R65.Stop
