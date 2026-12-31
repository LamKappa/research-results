import RP.SF165.Stop.Leads
import RP.SF165.Stop.Flow
import RP.SF165.Stop.Units

/-! Real state of the trial. Its links and its declaration graph are
distinct. Only the latter allows free passage in the next search. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}


structure Domain (V E D : Type) where
  g : Net V E D
  ids : Finset E
  points : Finset V
  p : V → ℚ
  rank : V → ℕ

/-- Bought trial IDs, marked sites, declared contacts, current prizes. -/
abbrev State (V E : Type) := (Finset E × Finset V) × Finset (V × V) × (V → ℚ)
abbrev Contract (V E : Type) := Lot V (TrialID V E)

def scale (t : ℕ) := Clock.z (Cfg.N-t)
theorem scale_step {t : ℕ} (ht : t < Cfg.N) :
    scale t = (1-Cfg.h)*scale (t+1) := by
  unfold scale
  rw [show Cfg.N-t = (Cfg.N-(t+1))+1 by omega,Clock.z_succ,mul_comm]

namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

structure Ok (d : Domain V E D) : Prop where
  nn : ∀ v, 0 ≤ d.p v
  pos : ∀ v ∈ d.points, 0 < d.p v
  gone : ∀ v ∉ d.points, d.p v = 0

structure Sound (d : Domain V E D) (s : State V E) : Prop where
  legal : s.1.1 ⊆ d.ids
  active : s.1.2 ⊆ d.points
  connects : ∀ e ∈ s.2.1, d.g.walk s.1.1 e.1 e.2
  nn : ∀ v, 0 ≤ s.2.2 v
  cap : ∀ v, s.2.2 v ≤ d.p v
  old : ∀ v ∉ s.1.2, s.2.2 v = d.p v
  grant : ∀ v, s.2.2 v < d.p v →
    ∃ u ∈ d.points, d.rank v ≤ d.rank u ∧ d.p u ≤ s.2.2 v ∧ d.g.walk s.1.1 v u

def start (d : Domain V E D) : State V E := ((∅,∅),∅,d.p)

omit [QCode V] [Fintype V] [DecidableEq V] in
theorem begin_ok (h : d.Ok) : d.Sound d.start :=
  ⟨empty_subset _,empty_subset _,by simp [start],h.nn,fun _ => le_rfl,
    fun _ _ => rfl,fun _ h' => (lt_irrefl _ h').elim⟩

def net (d : Domain V E D) : Net V (TrialID V E) D :=
  {d.g.overlay with cost := Sum.elim d.g.cost (fun _ => 0)
                    nn := by rintro (e|e); exact d.g.nn e; exact le_rfl}

def menu (d : Domain V E D) (s : State V E) := d.ids.disjSum s.2.1

def roots (d : Domain V E D) (s : State V E) :=
  Lead.roster d.g.jobGraph s.2.1 s.1.2 d.p

def fresh (d : Domain V E D) (s : State V E) := d.points \ s.1.2
def who (d : Domain V E D) (s : State V E) :=
  Lead.leader d.g.jobGraph s.2.1 s.1.2 d.p
def clan (d : Domain V E D) (s : State V E) :=
  Lead.group d.g.jobGraph s.2.1 s.1.2
def shop (d : Domain V E D) (t : ℕ) (s : State V E) : Shop V where
  keys := d.roots s ∪ d.fresh s
  fresh := d.fresh s
  origin := d.points
  prize := d.p
  priority := d.rank
  allow := decide (Cfg.m ≤ t)
  weight := scale (t+1)

def high (d : Domain V E D) (s : State V E) := Units.mass d.p (d.roots s)
def adjusted (d : Domain V E D) (s : State V E) (x : V) := peak s.2.2 (d.clan s x)
def low (d : Domain V E D) (s : State V E) := Units.mass (d.adjusted s) (d.roots s)
def book (d : Domain V E D) (t : ℕ) (s : State V E) :=
  d.g.bill s.1.1 + (1-scale t)*d.high s + scale t*d.low s

omit [DecidableEq E] in
theorem roots_sub (d : Domain V E D) (s : State V E) : d.roots s ⊆ s.1.2 :=
  Lead.sub ..

theorem Ok.shop_ok (hd : d.Ok) (hs : d.Sound s) (t : ℕ) : (d.shop t s).Ok := by
  have hu := union_subset ((d.roots_sub s).trans hs.active)
    (show d.fresh s ⊆ d.points from sdiff_subset)
  exact ⟨hu,subset_union_right,hd.nn,fun _ hv => hd.pos _ (hu hv),
    (Clock.z_pos _).le,Clock.z_le _⟩

omit [DecidableEq E] in
theorem start_empty (d : Domain V E D) (t : ℕ) : d.book t d.start = 0 := by
  simp [book,start,high,low,roots,Lead.roster,Units.mass]

omit [Fintype V] [QCode V] [DecidableEq E] in
theorem fresh_start (d : Domain V E D) : d.fresh d.start = d.points := by
  simp [fresh,start]

omit [DecidableEq E] in
theorem original (hd : d.Ok) (hx : x ∈ d.roots s) :
    peak d.p (d.clan s x) = d.p x := Lead.highest hd.nn hx

end Domain

end
end R65.Stop
