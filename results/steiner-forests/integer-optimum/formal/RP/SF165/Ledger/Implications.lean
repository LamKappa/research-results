import RP.SF165.Joint.Transfer
import RP.SF165.Supply.Prices
import RP.SF165.Supply.Spread

/-! C14 public arcs including the C17 addition from absent sources.
The latter never authorize an actual purchase on behalf of an absent row. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {b : Supply.ListOf D} {i j : Mask D} {d : D}
    {s w : Mask D → ℚ} {τ : ℚ}

abbrev Row (g : Net V E D) (P : Finset E) (h : History E) := ↥(g.labels P h)
def within (i j : Mask D) := j ≠ i ∧ activeD j ⊆ activeD i
def sizable (g : Net V E D) (P : Finset E) (h : History E) (t : ℚ) (i j : Mask D) :=
  within i j ∧ t*g.lastVisit P h j ≤ g.publicTime P h j

def subs (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :=
  (g.labels P h).filter (sizable g P h Cfg.ε i)

variable [DecidableEq D]
def listArc (b : Supply.ListOf D) (i j : Mask D) :=
  ∃ d ∈ (b.packet i).items,j d ≠ 0

def maxSubs : ℕ := 2*(10^24)^2

def arc (g : Net V E D) (P : Finset E) (h : History E) (b : Supply.ListOf D) (i j : Mask D) :=
  i = j ∨ sizable g P h Cfg.δ i j ∨
    i ∈ b.enabled ∧ (listArc b i j ∨ (subs g P h i).card ≤ maxSubs ∧ j ∈ subs g P h i)

def board (g : Net V E D) (P : Finset E) (h : History E) (b : Supply.ListOf D)
    (s : Mask D → ℚ) : Smooth.Market (Row g P h) where
  arc i j := arc g P h b i.val j.val
  y i := g.publicTime P h i.val
  s i := s i.val
  pr i := Pricing.priority g P h i.val
  f i := Pricing.fraction g P h i.val
  miss i := decide (i.val ∉ b.enabled)

theorem valid (hh : g.Progress P g.cost h) (hs : Supply.Stated g P h s) (b : Supply.ListOf D) :
    (board g P h b s).OK := by
  refine ⟨fun _ => Or.inl rfl,fun _ => g.public_nn ..,?_⟩
  intro i
  obtain ⟨h₁,h₂,h₃⟩ := Pricing.exposure_fraction hh i.property
  exact (Rate.classify_ok (hs _ i.property).1 (hs _ i.property).2 h₁ h₂ h₃).1

def adjust (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (i : Mask D) :=
  if i ∈ g.labels P h then max 0 (min Cfg.R (s i)) else 0

omit [DecidableEq D] in
theorem adjust_eq (hs : Supply.Stated g P h s) (hi : i ∈ g.labels P h) :
    adjust g P h s i = s i := by
  rw [adjust,ite_eq_left hi,min_eq_right (hs i hi).2,max_eq_right (hs i hi).1]

omit [DecidableEq D] in
theorem adjust_valid (s : Mask D → ℚ) : Supply.Stated g P h (adjust g P h s) := by
  intro i hi
  rw [adjust,ite_eq_left hi]
  exact ⟨le_max_left ..,max_le (by norm_num [Cfg.R]) (min_le_left ..)⟩

omit [DecidableEq D] in
theorem adjust_local (he : ∀ i ∈ g.labels P h,s i=w i) :
    adjust g P h s = adjust g P h w := by
  funext i
  unfold adjust
  split
  · next hi => rw [he i hi]
  rfl

theorem board_eq (hs : ∀ i ∈ g.labels P h,s i=w i) (b : Supply.ListOf D) :
    board g P h b s = board g P h b w := by
  have he : (fun i : Row g P h => s i.val) = (fun i => w i.val) :=
    funext fun i => hs _ i.property
  unfold board
  rw [he]

theorem value_eq (g : Net V E D) (P : Finset E) (h : History E)
    (b : Supply.ListOf D) (s : Mask D → ℚ) (hh : g.Progress P g.cost h) :
    Smooth.total (board g P h b s).y = g.volume h P := by
  rw [← labels_sum hh]
  exact sum_attach (g.labels P h) (g.publicTime P h)

end
end R65.Ledger
