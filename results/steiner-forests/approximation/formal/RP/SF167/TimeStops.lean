import RP.SF167.TimeStairs
namespace Tempo.Flight
open R67 R67.Net R67.Net.Band R67.Net.Band.Desk Finset
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [Fintype V]
    {g : Net V E D} {P F N : Finset E} {S A L H : Finset V}
    {d : Chart} {m : Scale} {p : V → ℚ} {a b : V} {k n : ℕ}
    {q : V → V → ℚ} {f : Sheet V E} {st : Printed V E} {z : Finset V × Finset V}
    {l : List (Finset V × Finset V)}
noncomputable section
open scoped Classical

def panel (p : V → ℚ) (S : Finset V) := (Desk.below p S,S \ Desk.below p S)
def pieces (p : V → ℚ) (n : ℕ) (S : Finset V) :=
  ((trail (Desk.below p) n S).filter (fun s => decide (s≠∅))).map (panel p)

omit [QCode V] in
theorem at_empty (p : V → ℚ) (n : ℕ) : pieces p n ∅=[] := by
  have he : Desk.below p ∅=∅ := subset_empty.mp (Desk.lower_subset ..)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pieces,trail,List.filter_cons,he]
    simpa only [pieces,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] using ih

def printStep (g : Net V E D) (N : Finset E) (p : V → ℚ) (k : ℕ)
    (z : Finset V × Finset V) (w : Printed V E) := Desk.push g N p z.1 z.2 k w

theorem printed (g : Net V E D) (N : Finset E) (p : V → ℚ) (k n : ℕ) (S : Finset V) :
    (pieces p n S).foldr (printStep g N p k) (initial g N p)=Desk.print g N p k n S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [Desk.print]
    split
    next h => rw [h,at_empty];rfl
    next h =>
      have hs : pieces p (n+1) S=panel p S :: pieces p n (below p S) := by
        rw [pieces,trail,List.filter_cons,ite_eq_left (decide_eq_true h),List.map_cons];rfl
      rw [hs,List.foldr_cons,ih];rfl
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

theorem Ready.pieces (hs : Ready m x S) (hp : CanCall m x p) :
    Ready m x (fun i => Flight.pieces (p i) (S i).card (S i)) := by
  have ht := hs.subsets.trail (f:=fun i => Desk.below (p i)) hs.serial hs
    (fun _ => Subset.rfl) (fun _ _ h => (Desk.lower_subset ..).trans h)
    (fun r _ ha _ => ha.downstairs (hp.via r))
  have hz := ht.filter (fun _ S => S≠∅) (fun _ _ h _ => h.ne (Ready.vac ..))
  have hu := hz.map (fun i => Flight.panel (p i)) (fun u _ ha _ =>
    (ha.downstairs (hp.via u)).zip (ha.diff (ha.downstairs (hp.via u))))
  exact hu.change fun i => by rw [length_serial];rfl

omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.area (hg : Given m x g) (hp : Ready m x p)
    {y : ∀ i,Desk.Test (V i)} (hy : Ready m x y) :
    Ready m x (fun i => Desk.area (p i) (y i)) := by
  have hx := hp.function hg.points
  have hw : Ready m x (fun i => Band.under (p i) (y i).1) := hg.points.keep _ fun r a ha _ =>
    let ht := hx r a ha
    ((Ready.fixed _ _ 0).ratLt ht).and (ht.ratLe ((hx.atValue hy.proj1).via r))
  apply hw.keep
  intro J j u r a ha _
  have ht := (hw.via r).labelUp (hx.via r) ha
  refine (Ready.remainder (hw.amount.list.via r) ht (hy.proj2.via r) ?_).neg
  intro i
  rw [← Flight.earns]
  exact (Flight.score_le ..).trans (trail_length ..).le

end Tempo
