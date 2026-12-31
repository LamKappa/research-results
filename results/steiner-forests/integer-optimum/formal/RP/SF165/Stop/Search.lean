import RP.SF165.Stop.OnePin
import RP.SF165.Stop.NoHit
import RP.SF165.Core.Params

/-! All tests use the current public prices. Only the winning material
is ever inserted. The absence of a winner is certified against arbitrary
connected comparison sets, without enumerating them. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F : Finset E} {L B S : Finset V} {x y : V}
    {p q : V → ℚ} {a b σ : ℚ}

namespace Shop
open Band
variable [Fintype V] [QCode V] [QCode E]
    {m : Shop V} {w : Lot V E} {u : V} {k : ℕ}

/-- Index is (pin, original cap witness, discounted cap witness). -/
abbrev Index (V : Type) := V × V × V

def tags (m : Shop V) :=
  (m.origin ×ˢ m.origin ×ˢ m.origin).filter fun u =>
    m.pinOK u.1 (m.prize u.2.1) (m.prize u.2.2)

def screen (m : Shop V) (q : V → ℚ) (u : V) (a b : ℚ) :=
  m.keys.filter fun v => m.fit u a b v ∧ Cfg.h*m.prize v ≤ q v

def sell (m : Shop V) (a b : ℚ) (r : Leaf.Hit V E) : Lot V E :=
  if r.1 then (r.2,a,b) else m.plain r.2.1 r.2.2

def panel (m : Shop V) (g : Net V E D) (N : Finset E) (k : ℕ)
    (q : V → ℚ) (u : V) (a b : ℚ) :=
  (Leaf.test g N (m.screen q u a b) m.prize q u (m.fee a b) k).image (m.sell a b)

def choices (m : Shop V) (g : Net V E D) (N : Finset E) (k : ℕ)
    (q : V → ℚ) :=
  m.tags.biUnion fun u => m.panel g N k q u.1 (m.prize u.2.1) (m.prize u.2.2)

def select (m : Shop V) (g : Net V E D) (N : Finset E) (k : ℕ) (q : V → ℚ) :=
  (m.choices g N k q).serial.head?

structure Hit (m : Shop V) (g : Net V E D) (N : Finset E)
    (q : V → ℚ) (w : Lot V E) : Prop where
  eligible : m.Valid g N w
  balance : ∀ v ∈ w.1.2, Cfg.h*m.prize v ≤ q v
  better : m.ask g w < ∑ v ∈ w.1.2, q v

def Miss (m : Shop V) (g : Net V E D) (N : Finset E) (q : V → ℚ) : Prop :=
  ∀ w, m.Valid g N w →
    (∑ v ∈ w.1.2, q v) ≤ m.ask g w + 5*Cfg.h*(∑ v ∈ w.1.2, m.prize v)

theorem panel_hit (hm : m.Ok) (hq : ∀ v ∈ m.keys, q v ≤ m.prize v)
    (hk : Enough shifts k) (ht : m.pinOK u a b)
    (hw : w ∈ m.panel g N k q u a b) : m.Hit g N q w := by
  obtain ⟨⟨r,F',B'⟩,hr,rfl⟩ := mem_image.mp hw
  have hi := Leaf.test_good hm.nn (fun _ hv => hq _ (mem_filter.mp hv).1) hk hr
  have hs : m.screen q u a b ⊆ m.keys := filter_subset _ _
  cases r with
  | true =>
    change Leaf.accepted g N (m.screen q u a b) q u (m.fee a b) F' B' at hi
    obtain ⟨hf,hb,hl,hc⟩ := hi
    exact ⟨pinned_ok ht hf (hb.trans hs) hl (fun _ hv => (mem_filter.mp (hb hv)).2.1),
      fun _ hv => (mem_filter.mp (hb hv)).2.2,hc⟩
  | false =>
    change Leaf.opening g N (m.screen q u a b) m.prize q F' B' at hi
    obtain ⟨hf,hb,hl,hc⟩ := hi
    exact ⟨plain_ok hf (hb.trans hs) hl,fun _ hv => (mem_filter.mp (hb hv)).2.2,
      (plain_fee m g F' B').trans_lt hc⟩

theorem selected (hm : m.Ok) (hq : ∀ v ∈ m.keys, q v ≤ m.prize v)
    (hk : Enough shifts k) (he : m.select g N k q = some w) : m.Hit g N q w := by
  have hw : w ∈ m.choices g N k q := mem_serial.mp
    (List.mem_of_mem_head? (show w ∈ (m.choices g N k q).serial.head? from he))
  obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hw
  exact panel_hit hm hq hk (mem_filter.mp hz).2 hw

end Shop

end
end R65.Stop
