import RP.SF165.Ledger.Errors
import RP.SF165.Public.Frame
import RP.SF165.Ledger.Extend
import RP.SF165.Ledger.Schedulers
import RP.SF165.Ledger.Reach
import RP.SF165.Ledger.Receipt
import RP.SF165.Rate.ActionCosts
import RP.SF165.Supply.Books

/-! All amounts on one common comparison. The grade and the menu are fixed
before assigning the actions. The incidence relations are assertions about
the given actual graph. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}


variable [Fintype E] [QCode V] [QCode D] [QCode E] in
structure Sheet (a : Season.Scene g P F h Y T)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (τ : ℚ) where
  n : ℕ
  grade : Graded n
  common : ∃ m,∀ J,a.cap J = m
  space : 25 * Season.threshold Season.rounds ≤ Supply.Grades.seats
  short : Season.threshold Season.rounds ≤ Supply.Grades.mStar
  exposed : Role.Offered g P h L n
  books : Supply.Pins.Books g P h s₀ L
  fee : 0 ≤ τ
  total : (g.labels P h).card*τ=Cfg.ε*g.volume h P
  smallOrder : Supply.Rejects g P h Cfg.phys (Supply.awards g P h s₀ τ) Supply.Grades.seats
  material : ∀ k,Supply.Pins.Denied g P h s₀ τ L k

def kind (g : Net V E D) (P : Finset E) (h : History E)
    (s₀ : Mask D → ℚ) (i : Mask D) :=
  Rate.classify (Pricing.priority g P h i) (s₀ i)
def missing (L : Supply.ListOf D) (i : Mask D) : Bool := decide (i ∉ L.enabled)
def onBook (A : Rate.Atlas) (g : Net V E D) (P : Finset E) (h : History E)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (z : Row g P h → Rate.Index) (i : Mask D) :=
  A.action (Pricing.priority g P h i) (s₀ i) (Pricing.fraction g P h i)
    (missing L i) (if hi : i ∈ g.labels P h then z ⟨i,hi⟩ else 0)

structure Pays (g : Net V E D) (P : Finset E) (h : History E) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) : Prop where
  money : ∀ i ∈ g.labels P h,Rate.Paid (kind g P h s₀ i) (s₀ i)
    (Pricing.fraction g P h i) (missing L i) (z i)
  compatible : ∀ i ∈ g.labels P h,∀ j ∈ g.labels P h,arc g P h L i j →
    ((z i).sendB=true → (z j).notify=true) ∧ (z i).allow ≤ (z j).hazard

omit tune in
theorem entry (A : Rate.Atlas) (g : Net V E D) (P : Finset E) (h : History E)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (z : Row g P h → Rate.Index) (i : Row g P h) :
    onBook A g P h L s₀ z i.val = (board g P h L s₀).act A i (z i) := by
  rw [onBook,dite_eq_left i.property]
  rfl

omit tune in
theorem pays (hh : g.Progress P g.cost h) (hs : Supply.Stated g P h s₀) (A : Rate.Atlas)
    {z : Row g P h → Rate.Index} (hg : (board g P h L s₀).Sound z) :
    Pays g P h L s₀ (onBook A g P h L s₀ z) := by
  constructor
  · intro i hi
    have hv := (valid hh hs L).2.2 ⟨i,hi⟩
    exact A.action_paid hv _ _
  · intro i hi j hj he
    rw [entry A g P h L s₀ z ⟨i,hi⟩,entry A g P h L s₀ z ⟨j,hj⟩]
    exact hg ⟨i,hi⟩ ⟨j,hj⟩ he

end
end R65.Ledger
