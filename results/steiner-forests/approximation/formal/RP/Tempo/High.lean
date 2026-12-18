import RP.Tempo.Play
namespace Tempo
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R85.Net R85.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

open R85.Net.Band R85.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}

open R85.Orders

namespace Public
variable (hh : Public m x g P h)
include hh
theorem stages {k : ℕ} (h₀ : Enough Band.shifts k)
    (hp : Ready m x p) (hr : ∀ i,(g i).Roster (P i) (h i) (S i) (p i)) (n : ℕ) :
    Ready m x (fun i => (Track.itinerary (g i) (hr i)
      (fun r => Desk.scanner ((g i).scaled (hr i) r) ((g i).menu (P i) (h i) (p i)) h₀)
      n).items) := by
  have ht := hh.trials hp
  induction n with
  | zero =>
    refine ((hh.scaled hr 0).level ht hp hh.volume h₀ (Ready.vac ..)).change ?_
    intro i;rw [Track.itinerary];rfl
  | succ n ih =>
    refine ((hh.scaled hr (n+1)).level ht hp hh.volume h₀ ih).change ?_
    intro i;rw [Track.itinerary];rfl

theorem high {k : ℕ} (h₀ : Enough Band.shifts k)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => (Track.high (g i) h₀ (hp i)).actual) :=
  hh.deliver (hh.stages h₀ hh.refund.proj2 (fun i => Track.read_ok (g i) (hp i)) R85.levels)

theorem upper (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => (Track.upper (g i) (hp i)).actual) :=
  hh.high Track.wide hp
end Public

theorem sameStop {V E D : Type} [QCode D] [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {g : Net V E D}
    {P : Finset E} {h : History E} (a : g.HighRun P h)
    (u : ((g.labels P h).Nonempty → Workshop E D)) :
    (Net.book a u).stop=a.actual := by
  rw [Net.book];split <;> rfl

theorem Given.stop (hg : Given m x g) (hp : Ready m x P)
    (M : R85.Setup) :
    Ready m x (fun i => (M.market (g i) (order (E i)) (P i)).stop) := by
  apply hg.possible.branch
  · intro J j y r ho
    have hh := (hg.ordinaryData hp).via r
    have hw (i) := (g (j i)).ordinary_spec (ho i) (order (E (j i))) (listed _) (P (j i))
    exact (hh.upper hw).change fun i => by
      rw [Setup.market,dite_eq_left (And.intro (ho i) (listed _))]
      exact (sameStop ..).symm
  intro J j y r ho
  exact (Ready.vac m y (fun i => E (j i))).change fun i => by
    rw [Setup.market,dite_eq_right (fun h => ho i h.1)];rfl

theorem Given.completeMarket (hg : Given m x g) (hp : Ready m x P)
    (M : R85.Setup) :
    Ready m x (fun i => M.market (g i) (order (E i)) (P i)) :=
  Ready.bindBook (hg.stop hp M) (hg.books hp M)

theorem Given.row (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => Orders.row (g i) (order (E i)) (P i)) :=
  hg.completeMarket hp (R85.Era.Season.Scene.fixed ())

theorem Given.front (hg : Given m x g) :
    CanCall m x (fun i => Orders.row (g i) (order (E i))) :=
  fun ⦃_ _ _⦄ r _ h => (hg.via r).row h
end Tempo
