import RP.SF167.Printed
import RP.SF167.PortPicks
import RP.SF167.PortOrder
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
abbrev Prices (D : Type) := Mask D → ℚ

def bounded {I : Type} [DecidableEq I] (S : Finset I) (n : ℕ) := picks S (min S.card n)
theorem bounded_iff {n : ℕ} {I : Type} [DecidableEq I] {X Y : Finset I} :
    X ∈ bounded Y n ↔ X ⊆ Y ∧ X.card ≤ n := by
  simp only [bounded,in_picks,le_min_iff]
  exact and_congr_right fun h => and_iff_right (card_le_card h)

structure Probe (D : Type) where
  root : Finset D
  base : Finset (Mask D)
  pool : Finset (Mask D)

structure Stock (E D : Type) where
  buys : Finset E
  paid : Finset (Mask D)
  main : Bool

def fixed (q : Probe D) (t : Bool) := if t then q.root else ∅
def stack (q : Probe D) (t : Bool) := if t then q.base else ∅

variable {V E D : Type} [Fintype D] [DecidableEq D] [DecidableEq E]
def columnOf (P : Finset E) (f : Mask D → Pouch D) (q : Probe D) (z : Stock E D) :=
  Port.onNames (z.buys \ P) (fixed q z.main ∪ Pouch.collected f z.paid) (stack q z.main ∪ z.paid)

structure Gainful (g : Net V E D) (f : Mask D → Pouch D) (u : Prices D)
    (q : Probe D) (z : Stock E D) : Prop where
  subset : z.paid ⊆ q.pool
  main : g.onNames (fixed q z.main) z.buys
  extra : ∀ i ∈ z.paid,Known g f z.buys i
  cheap : p*g.bill z.buys < ∑ i ∈ stack q z.main ∪ z.paid,u i

abbrev Program (E D : Type) := Prices D → Probe D → Option (Stock E D)

abbrev Rules (V D : Type) := Prices D → Finset (Mask D) → (V × V → ℚ) → Prop

variable [Fintype E] [DecidableEq V] [Fintype V]
def Certified (g : Net V E D) (f : Mask D → Pouch D) (u : Prices D)
    (l : Rules V D) (q : Probe D) (k t : ℕ) :=
  ∀ K ⊆ q.pool,K.card ≤ k → ∃ pr : V × V → ℚ,(∀ e,0 ≤ pr e) ∧ l u (q.pool \ K) pr ∧
    ∀ c, g.Job pr (q.root ∪ Pouch.collected f K) t c → (∑ i ∈ q.base,u i)+(∑ i ∈ K,u i) ≤ c

def OfferRow (g : Net V E D) (f : Mask D → Pouch D) (u : Prices D)
    (l : Rules V D) (A : Finset D) (S : Finset (Mask D))
    (k t : ℕ) (v : Finset (Mask D) → ℚ) :=
  ∃ K ⊆ S,K.card ≤ k ∧ ∀ L,S \ K ⊆ L → Disjoint K L →
    ∀ pr,l u L pr → ∃ I ⊆ S,g.Job pr (A ∪ Pouch.collected f K) t (v I + ∑ i ∈ K,u i)

end
end R67.Parcel
