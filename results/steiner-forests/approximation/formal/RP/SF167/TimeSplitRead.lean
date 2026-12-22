import RP.SF167.TimeSplitTrace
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

open Rebate
variable {key : ∀ i,E i → Finset (V i)} {n : I → ℕ}
    {z : ∀ i,ListState (V i) (E i)} {r₀ : ∀ i, PaidState (V i)}
    {l : ∀ i,List (ListState (V i) (E i))}


namespace Given
variable (hg : Given m x g) (hk : CanCall m x key)
include hg

omit [(i : I) → DecidableEq (D i)] in
theorem face (hf : Ready m x F) (ha : Ready m x a) :
    CanCall m x (fun i => (g i).face (F i) (a i)) :=
  fun ⦃_ _ _⦄ r _ he => ((hg.block hf ha).via r).diff
    ((hg.via r).block ((hf.via r).erase he) (ha.via r))

omit [(i : I) → DecidableEq (D i)] in
theorem partEdges (hf : Ready m x F) (hl : Ready m x L) (hs : Ready m x S) :
    Ready m x (fun i => (g i).partEdges (F i) (L i) (S i)) :=
  hl.keep _ fun r _ he _ =>
    ((hg.via r).block (hf.via r) (hg.ends r _ he).proj1).eq (hs.via r)

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem noPrice :
    Ready m x (fun i => Rebate.clear (V i)) :=
  (Ready.vac m x V).zip (hg.points.constantTable (Ready.fixed _ _ (0:ℚ)))

include hk
omit [(i : I) → DecidableEq (D i)] in
theorem panelKeys (hz : Ready m x z) :
    Ready m x (fun i => Rebate.keys (key i) (z i)) :=
  hg.edges.greedy (fun ⦃_ _ _⦄ r _ he => (hz.proj1.proj2.via r).inter (hk r _ he))
    hz.proj1.proj1.serial (Ready.vac ..)

omit [(i : I) → DecidableEq (D i)] in
theorem paidTo (hz : Ready m x z) (hb : Ready m x B) :
    Ready m x (fun i => Calc.winners (key i) (z i).1.1 (z i).1.2 (B i)) := by
  apply hg.points.greedy _ hz.proj1.proj2.serial hb
  intro J j y r a ha
  exact (hz.proj1.proj1.via r).keep _ fun u _ he _ =>
    (ha.via u).setMem (hk (r.comp u) _ he)

omit [(i : I) → DecidableEq (D i)] in
theorem feeOf (ha : Ready m x a) (hz : Ready m x z) :
    Ready m x (fun i => chargeAt (key i) (a i) (z i)) := by
  have hp := hz.proj2.proj1.function hg.points
  have hw := hz.proj2.proj2.function hg.edges
  have hv := hz.proj1.proj2.mapSet (fun i => (z i).2.1) fun r b hb => hp r b hb
  have ht := (hg.panelKeys hk hz).mapSet (fun i => (z i).2.2) fun r b hb => hw r b hb
  exact ((hp.atValue ha).insert (hv.union ht)).minimum (fun _ => insert_nonempty ..)

omit [(i : I) → DecidableEq (D i)] in
theorem slide (ha : Ready m x a) (hz : Ready m x z) :
    Ready m x (fun i => Rebate.slide (key i) (a i) (z i)) := by
  have hp := hz.proj2.proj1.function hg.points
  have hw := hz.proj2.proj2.function hg.edges
  have hr := hg.feeOf hk ha hz
  have hk' := hg.panelKeys hk hz
  have hl : CanCall m x (fun i => dropAll (z i).2.1 (chargeAt (key i) (a i) (z i))) :=
    fun ⦃_ _ _⦄ r b hb => (hp r b hb).subRat (hr.via r)
  have hq : CanCall m x (fun i =>
      cutPrice (z i).2.2 (chargeAt (key i) (a i) (z i)) (Rebate.keys (key i) (z i))) :=
    fun ⦃_ _ _⦄ r b hb => (hw r b hb).subRat
      ((hb.setMem (hk'.via r)).ite (hr.via r) (Ready.fixed ..))
  exact ((hz.proj1.proj1.live hq).zip (hz.proj1.proj2.live hl)).zip
    ((hg.points.table hl).zip (hg.edges.table hq))

omit [(i : I) → DecidableEq (D i)] in
theorem upstairs (ha : Ready m x a) (hz : Ready m x z) (hr : Ready m x r₀) :
    Ready m x (fun i => reverseOne (key i) (a i) (z i) (r₀ i)) := by
  have hs := hg.paidTo hk hz hr.proj1
  have ht := hg.feeOf hk ha hz
  have hw : Ready m x (fun i => award (Calc.winners (key i) (z i).1.1 (z i).1.2 (r₀ i).1)
      (chargeAt (key i) (a i) (z i)) (r₀ i).2) :=
    hg.points.table fun ⦃_ _ _⦄ r _ hv => ((hg.points.via r).readTable (hr.proj2.via r) hv).add
      ((hv.setMem (hs.via r)).ite (ht.via r) (Ready.fixed ..))
  exact (ha.setMem hz.proj1.proj2).ite (hs.zip hw) hg.noPrice
end Given
end Tempo
