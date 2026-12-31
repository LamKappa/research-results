import RP.SF165.App.Halt
import RP.SF165.Ledger.Receipt

namespace R65.App
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {b : Supply.ListOf D} {i j : Mask D} {d : D}
    {s w : Mask D → ℚ} {τ : ℚ}

variable [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E]
variable {A : Rate.Atlas} {x : Exposure} {S : Finset E} {hp : (g.labels P h).Nonempty}
variable {k : ℕ}


def Request (g : Net V E D) (P : Finset E) :=
  g.possible ∧ g.free ⊆ P ∧ ¬g.serves P

def idle (E : Type) : Offer E Sale.M := ⟨∅,fun _ => ∅⟩

omit [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D] [QCode V] [QCode E] [QCode D] in
theorem paid_idle (he : g.serves P) : (idle E).Good g P := by
  constructor
  · change g.serves (P ∪ ∅)
    simpa using he
  · have hx : g.bill ∅ = 0 := sum_empty
    have hn : 0 ≤ Cfg.r-Cfg.ν := by norm_num [Cfg.r,Cfg.ν]
    have hv : (idle E).inc g P (g.opt P) = 0 := by simp [idle,Offer.inc,hx]
    rw [hv,mul_zero,add_zero]
    exact hx.trans_le (mul_nonneg hn (g.opt_nonneg _))

abbrev ordinary (g : Net V E D) (P : Finset E) := g.ordinary (Orders.order E) P

omit [DecidableEq D] [Fintype D] [QCode V] [QCode D] in
theorem step (hr : Request g P) : g.Progress P g.cost (ordinary g P) :=
  g.ordinary_spec hr.1 _ (Orders.listed E) P

omit [QCode V] [DecidableEq D] in
theorem required (hr : Request g P) : (g.labels P (ordinary g P)).Nonempty :=
  Net.alive_label (step hr) (Public.starts (step hr) hr.2.1 hr.2.2)

def index (hr : Request g P) : D :=
  let _ := (Public.nonempty hr.2.2).1
  Parcel.first D

def run (A : Rate.Atlas) (k : ℕ) (hr : Request g P) :=
  Ledger.issued A g P (ordinary g P) (required hr) (index hr)
    (halt g P (ordinary g P) k)

def offer (A : Rate.Atlas) (k : ℕ) (g : Net V E D) (P : Finset E) : Offer E Sale.M :=
  if hr : Request g P then
    Sale.combine (run A k hr) g (g.publicTime P (ordinary g P))
  else idle E

def algorithm (A : Rate.Atlas) (k : ℕ) : Rule Sale.M := fun g P => offer A k g P

theorem assigned (hr : Request g P) (A : Rate.Atlas) (k : ℕ) :
    offer A k g P = Sale.combine (run A k hr) g (g.publicTime P (ordinary g P)) :=
  dite_eq_left hr

theorem halts (hr : Request g P) (A : Rate.Atlas) (k : ℕ) :
    (offer A k g P).stop = halt g P (ordinary g P) k := by
  rw [assigned hr]
  rfl

theorem feasible (hg : g.possible) (hp : g.free ⊆ P) (A : Rate.Atlas) (k : ℕ) :
    g.completes P (offer A k g P).stop := by
  by_cases h : g.serves P
  · rw [offer,dite_eq_right (show ¬Request g P from fun h' => h'.2.2 h)]
    exact (paid_idle h).1
  · have hr : Request g P := ⟨hg,hp,h⟩
    rw [halts hr]
    exact (actual (step hr) k).1

end
end R65.App
