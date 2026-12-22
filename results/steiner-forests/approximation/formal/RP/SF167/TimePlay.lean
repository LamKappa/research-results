import RP.SF167.TimeDeskRun
namespace Tempo.Flight
open R67 R67.Net R67.Net.Band R67.Net.Band.Desk Finset
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [Fintype V]
    {g : Net V E D} {P F N : Finset E} {S A L H : Finset V}
    {d : Chart} {m : Scale} {p : V → ℚ} {a b : V} {k n : ℕ}
    {q : V → V → ℚ} {f : Sheet V E} {st : Printed V E} {z : Finset V × Finset V}
    {l : List (Finset V × Finset V)}
noncomputable section
open scoped Classical

open Function

def step (g : Net V E D) (p : V → ℚ) (Y : ℚ) (scan : g.Scanner N) (F : Finset E) :=
  match scan.run (less (allowance V Y) (Track.price g F p)) with
  | none => F
  | some (T,S) => Track.changeBy g F p T S

theorem run (g : Net V E D) (p : V → ℚ) (Y : ℚ)
    (scan : g.Scanner N) (n : ℕ) (F : Finset E) :
    (step g p Y scan)^[n] F=Track.play g p Y scan n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Track.play]
    cases hv : scan.run (less (allowance V Y) (Track.price g F p)) with
    | none =>
      have h : step g p Y scan F=F := by rw [step,hv]
      rw [iterate_fixed h]
    | some q => rw [iterate_succ_apply,step,hv,ih]

end
end Tempo.Flight
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

open R67.Net.Band R67.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}


namespace Given
variable (hg : Given m x g) (hn : Ready m x N) (hp : Ready m x p) (ht : Ready m x t)
include hg
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem allowance (ht : Ready m x t) :
    Ready m x (fun i => Net.allowance (V i) (t i)) :=
  ((Ready.fixed _ _ R67.Δ).mul ht).div hg.points.totalCount.ready.coe

include hp ht
omit [(i : I) → DecidableEq (D i)] in
theorem discounted (hf : Ready m x F) :
    Ready m x (fun i => less (Net.allowance (V i) (t i)) (Track.price (g i) (F i) (p i))) := by
  have hr := (hg.salesPrice hf hp).function hg.points
  have he := hg.allowance ht
  exact hg.points.table fun ⦃_ _ _⦄ r _ ha =>
    (Ready.fixed _ _ (0:ℚ)).ratMax ((hr r _ ha).subRat (he.via r))

include hn
theorem changeStep {k : ℕ} (h₀ : Enough Band.shifts k) (hf : Ready m x F) :
    Ready m x (fun i => Flight.step (g i) (p i) (t i)
      (Desk.scanner (g i) (N i) h₀) (F i)) := by
  have he := hg.reader hn k (hg.discounted hp ht hf)
  apply he.byOption
  · exact fun r h => (hf.via r).change fun i => by dsimp only [Flight.step,Desk.scanner];rw [h]
  intro J j y r z hz hh
  exact ((hg.via r).changeBy (hf.via r) (hp.via r) hz.proj1 hz.proj2).change
    fun i => by dsimp only [Flight.step,Desk.scanner];rw [hh]

theorem level {k : ℕ} (h₀ : Enough Band.shifts k) (hf : Ready m x F) :
    Ready m x (fun i => Track.level (g i) (p i) (t i) (Desk.scanner (g i) (N i) h₀) (F i)) := by
  have hl : Meter m x (fun i => Net.rounds (V i)) :=
    (Meter.fixed _ _ 200000000).mul hg.points.totalCount
  let e := fun i => Flight.step (g i) (p i) (t i) (Desk.scanner (g i) (N i) h₀)
  have hz := (Capped.field hg.edges).cycle (f:=e) hl (hg.settleSet hf hp)
    (fun _ _ _ => trivial) fun r _ ha _ => (hg.via r).changeStep (hn.via r)
      (hp.via r) (ht.via r) h₀ ha
  exact hz.change fun i => Flight.run ..
end Given
end Tempo
