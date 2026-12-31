import RP.SF165.Stop.Miss
import RP.SF165.Stop.Bake

/-! The public bidding procedure sees only the current graph and
the representative prizes. Dual comparisons quantify over all signed
bids, including those below the low-value threshold. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F : Finset E} {L B S : Finset V} {x y : V}
    {p q : V → ℚ} {a b σ : ℚ}

namespace Shop
open R65.Stop.Units
variable {m : Shop V} {w : Lot V E} {k : ℕ}

def dual (m : Shop V) (g : Net V E D) (N : Finset E) (q : V → ℚ) :=
  ∀ w, m.Valid g N w → (∑ v ∈ w.1.2, q v) ≤ m.ask g w

def affords (m : Shop V) (g : Net V E D) (N : Finset E) (c : ℚ) :=
  ∀ q, m.dual g N q → mass q m.keys ≤ c

omit [DecidableEq V] in
theorem dual.cell (h : m.dual g N q) (hm : m.Ok) (hx : x ∈ m.keys) : q x ≤ m.prize x := by
  have hh := h _ (single_ok hm hx)
  rw [single_fee] at hh
  simpa [single] using hh

omit [DecidableEq V] in
theorem default_upper (g : Net V E D) (N : Finset E) (hm : m.Ok) :
    m.affords g N (mass m.prize m.keys) :=
  fun _ h => sum_le_sum fun _ hx => h.cell hm hx

omit [DecidableEq V] in
theorem affords.nn (h : m.affords g N a) (hm : m.Ok) : 0 ≤ a := by
  have hh := h (fun _ => 0) (fun _ hw => by rw [sum_const_zero]; exact ask_nn hm hw)
  simpa [mass] using hh

omit [DecidableEq V] in
theorem affords.raise (h : m.affords g N a) (hb : a ≤ b) : m.affords g N b :=
  fun _ hq => (h _ hq).trans hb

omit [DecidableEq V] in
theorem affords.priced (hb : m.affords g N a) (h : m.Miss g N q) :
    mass q m.keys ≤ a + 5*Cfg.h*mass m.prize m.keys := by
  have hd : m.dual g N (fun v => q v - 5*Cfg.h*m.prize v) := by
    intro w hw
    rw [sum_sub_distrib,← mul_sum]
    exact sub_le_iff_le_add.mpr (h w hw)
  have hu := hb _ hd
  unfold mass at hu ⊢
  rw [sum_sub_distrib,← mul_sum] at hu
  exact sub_le_iff_le_add.mp hu

variable [Fintype V] [QCode V] [QCode E]

def auction (m : Shop V) (g : Net V E D) (N : Finset E) (k : ℕ) : Auction V (Lot V E) where
  keys := m.keys
  price := m.prize
  area w := w.1.2
  cost := m.ask g
  choose := m.select g N k
  solo := m.single

theorem legal (hm : m.Ok) (hk : Band.Enough Band.shifts k)
    (hb : m.affords g N a) :
    (m.auction g N k).Rules (m.Valid g N) a := by
  refine ⟨hm.pos,?_,fun _ hq he => hb.priced (missed hm hq hk he),
    fun _ hx => ⟨single_ok hm hx,rfl,single_fee ..⟩⟩
  intro q hq w hw
  have hu := selected hm hq hk hw
  refine ⟨hu.eligible,?_,hu.eligible.keys,hu.balance,hu.better.le⟩
  exact nonempty_of_ne_empty fun he => by
    have hc := hu.better
    change w.1.2 = ∅ at he
    rw [he,sum_empty] at hc
    exact hc.not_ge (ask_nn hm hu.eligible)

end Shop

end
end R65.Stop
